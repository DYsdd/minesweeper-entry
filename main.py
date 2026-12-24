import posix

_UT = bytes.maketrans(b"?012345678", b"1000000000")
_ZT = bytes.maketrans(b"?012345678", b"0100000000")
_DT = bytes.maketrans(b"?012345678", b"0011111111")


def _conv(a, b, cap):
    out = 0
    while b:
        lsb = b & -b
        out |= (a << (lsb.bit_length() - 1)) & cap
        b ^= lsb
    return out


def solve_board(rows, cols, total_mines, grid):
    raw = b"".join(grid)
    unk = int(raw.translate(_UT), 2)
    ut = unk.bit_count()
    if not total_mines or total_mines == ut:
        return (ut, 0) if total_mines else (0, ut)

    n = rows * cols
    nl = ((1 << cols - 1) - 1) * (((1 << n) - 1) // ((1 << cols) - 1))
    nr = nl << 1
    sm = ss = 0
    m_rem = total_mines

    # Stage 0: bitwise 2D dilation for '0' clearance and frontier digits
    if 48 in raw:
        zm = int(raw.translate(_ZT), 2)
        h = zm | (zm & nl) << 1 | (zm & nr) >> 1
        if fs := unk & (h | h << cols | h >> cols):
            ss += fs.bit_count()
            unk ^= fs
            if m_rem == unk.bit_count():
                return sm + m_rem, ss

    h = unk | (unk & nl) << 1 | (unk & nr) >> 1
    dm = int(raw.translate(_DT), 2) & (h | h << cols | h >> cols)
    cons = {}
    new_m = new_s = 0
    while dm:
        lsb = dm & -dm
        h = lsb | (lsb & nl) << 1 | (lsb & nr) >> 1
        cm = (h | h << cols | h >> cols) & unk
        t = raw[n - lsb.bit_length()] - 48
        if t == cm.bit_count():
            new_m |= cm
        else:
            cons[cm] = t
        dm ^= lsb

    # Stage 1: single-constraint propagation + up to 2 pairwise passes
    masks = list(cons)
    targets = list(cons.values())
    p_pass = 0
    while True:
        did = False
        while new_m or new_s:
            did = True
            touched = new_m | new_s
            unk ^= touched
            mc = new_m.bit_count()
            sm += mc
            m_rem -= mc
            ss += new_s.bit_count()
            if not m_rem:
                return sm, ss + unk.bit_count()
            if m_rem == (ru := unk.bit_count()):
                return sm + ru, ss
            nxt_m = nxt_s = 0
            nml = []
            ntl = []
            for cm, t in zip(masks, targets):
                if cm & touched:
                    t -= (cm & new_m).bit_count()
                    if not (cm := cm & unk):
                        continue
                    if not t:
                        nxt_s |= cm
                        continue
                    if t == cm.bit_count():
                        nxt_m |= cm
                        continue
                nml.append(cm)
                ntl.append(t)
            masks, targets = nml, ntl
            new_m, new_s = nxt_m, nxt_s

        if did:
            cons = dict(zip(masks, targets))
            masks = list(cons)
            targets = list(cons.values())
        nc = len(masks)
        if nc <= 1:
            if nc:
                unk ^= masks[0]
                m_rem -= targets[0]
            masks = []
            break
        if p_pass >= 2:
            break
        p_pass += 1

        upd = False
        for i in range(nc):
            if not (mA := masks[i]):
                continue
            tA = targets[i]
            for j in range(i + 1, nc):
                if not (inter := mA & (mB := masks[j])):
                    continue
                tB = targets[j]
                if inter == mA or inter == mB:
                    upd = True
                    if inter == mA:
                        dm, dt, idx_k = mB ^ mA, tB - tA, j
                    else:
                        dm, dt, idx_k = mA ^ mB, tA - tB, i
                    if not dt:
                        new_s |= dm
                        masks[idx_k] = 0
                    elif dt == dm.bit_count():
                        new_m |= dm
                        masks[idx_k] = 0
                    else:
                        masks[idx_k], targets[idx_k] = dm, dt
                    if idx_k == i:
                        if not masks[i]:
                            break
                        mA, tA = dm, dt
                elif d := tA - tB:
                    a, b = (mA ^ inter, mB ^ inter) if d > 0 else (mB ^ inter, mA ^ inter)
                    if abs(d) == a.bit_count():
                        new_m |= a
                        new_s |= b
                        upd = True
        if not upd:
            break
        cons = {cm: t for cm, t in zip(masks, targets) if cm}
        masks = list(cons)
        targets = list(cons.values())

    # Stage 2: active-cell signatures -> shared twins + private twins
    nc = len(masks)
    sigs = [0] * (n + 1)
    act = []
    for ci, m in enumerate(masks):
        bit = 1 << ci
        while m:
            lsb = m & -m
            bl = lsb.bit_length()
            if not (prev := sigs[bl]):
                act.append(bl)
            sigs[bl] = prev | bit
            m ^= lsb

    out_c = unk.bit_count() - len(act)
    sig_w = {}
    for bl in act:
        s = sigs[bl]
        sig_w[s] = sig_w.get(s, 0) + 1

    priv_w = [0] * nc
    sws = []
    c2v = [[] for _ in range(nc)]
    v2c = []
    for sig, w in sig_w.items():
        if not (sig & (sig - 1)):
            priv_w[sig.bit_length() - 1] = w
        else:
            v = len(sws)
            sws.append(w)
            vcs = []
            while sig:
                lsb = sig & -sig
                ci = lsb.bit_length() - 1
                c2v[ci].append(v)
                vcs.append(ci)
                sig ^= lsb
            v2c.append(vcs)

    for ci, vs in enumerate(c2v):
        if not vs:
            m_rem -= targets[ci]

    nv = len(sws)
    if not nv:
        if out_c:
            if not m_rem:
                ss += out_c
            elif m_rem == out_c:
                sm += out_c
        return sm, ss

    # Stage 3 + 4: BFS components + Zero-Edge Invertible SWAR Frontier DP
    vis = [False] * nv
    cloc = [-1] * nc
    mcap = (1 << (m_rem + 1)) - 1
    cdata = []
    cmasks = []

    for seed in range(nv):
        if vis[seed]:
            continue
        cv_l = [seed]
        vis[seed] = True
        cc_l = []
        head = 0
        while head < len(cv_l):
            cv = cv_l[head]
            head += 1
            for ci in v2c[cv]:
                if cloc[ci] == -1:
                    cloc[ci] = len(cc_l)
                    cc_l.append(ci)
                    for nb in c2v[ci]:
                        if not vis[nb]:
                            vis[nb] = True
                            cv_l.append(nb)

        mc = len(cc_l)
        rem_v = [len(c2v[ci]) for ci in cc_l]
        lws = []
        lvcs = []
        first = [-1] * mc
        last = [-1] * mc
        rcap = [0] * mc
        for v in cv_l:
            st_i = len(lws)
            w = sws[v]
            lcs = [cloc[ci] for ci in v2c[v]]
            lws.append(w)
            lvcs.append(lcs)
            for lc in lcs:
                if first[lc] < 0:
                    first[lc] = st_i
                last[lc] = st_i
                rcap[lc] += w
                rem_v[lc] -= 1
                if not rem_v[lc] and (pw := priv_w[cc_l[lc]]):
                    last[lc] = len(lws)
                    rcap[lc] += pw
                    lws.append(pw)
                    lvcs.append((lc,))

        send = []
        csh = [-1] * mc
        for lc in range(mc):
            fs, ls = first[lc], last[lc]
            if fs == ls:
                continue
            for si, se in enumerate(send):
                if se < fs:
                    send[si] = ls
                    csh[lc] = si * 4
                    break
            else:
                csh[lc] = len(send) * 4
                send.append(ls)

        k = len(lws)
        cur_dp = {0: 1}
        smeta = [None] * k
        fwd = [cur_dp]
        for step in range(k):
            w = lws[step]
            lo_i, hi_i = 0, w
            badd = vsub = esub = emask = cpack = 0
            fsh = -1
            for lc in lvcs[step]:
                rcap[lc] -= w
                ca, sh = rcap[lc], csh[lc]
                if first[lc] == step:
                    t = targets[cc_l[lc]]
                    if t < hi_i:
                        hi_i = t
                    if t - ca > lo_i:
                        lo_i = t - ca
                    if last[lc] > step:
                        badd += t << sh
                        vsub += 1 << sh
                else:
                    bsh = 1 << sh
                    esub += bsh
                    emask |= 15 << sh
                    vsub += bsh
                    if last[lc] == step:
                        fsh = sh
                    else:
                        cpack |= ca << sh

            G = esub << 3
            cap_g = cpack | G
            nxt_dp = {}
            ng = nxt_dp.get
            if fsh >= 0:
                solo = esub == (1 << fsh)
                for st, fm in cur_dp.items():
                    val = (st >> fsh) & 15
                    if lo_i <= val <= hi_i and (solo or not ((rem := (st & emask) - val * esub) & G) and ((cap_g - rem) & G) == G):
                        ns = st + badd - val * vsub
                        nxt_dp[ns] = ng(ns, 0) | (fm << val)
            else:
                vals = range(lo_i, hi_i + 1)
                for st, fm in cur_dp.items():
                    bs = st + badd
                    sx = st & emask
                    for val in vals:
                        if esub:
                            rem = sx - val * esub
                            if rem & G:
                                break
                            if ((cap_g - rem) & G) != G:
                                continue
                        ns = bs - val * vsub
                        nxt_dp[ns] = ng(ns, 0) | (fm << val)
            smeta[step] = (lo_i, hi_i, badd, vsub)
            cur_dp = nxt_dp
            fwd.append(cur_dp)

        cmasks.append(cur_dp.get(0, 0) & mcap)
        cdata.append((k, lws, smeta, fwd))

    # Stage 5: Global M combination + outside settlement
    ncomp = len(cmasks)
    if ncomp == 1:
        all_bm = cmasks[0]
    else:
        pref = [1] * (ncomp + 1)
        suff = [1] * (ncomp + 1)
        for i in range(ncomp):
            pref[i + 1] = _conv(cmasks[i], pref[i], mcap)
            j = ncomp - 1 - i
            suff[j] = _conv(cmasks[j], suff[j + 1], mcap)
        all_bm = pref[ncomp]

    if out_c:
        om = bool(all_bm & ((1 << m_rem) - (1 << max(0, m_rem - out_c))))
        os_ = bool(all_bm & ((1 << m_rem + 1) - (1 << max(0, m_rem + 1 - out_c))))
        if om != os_:
            sm += out_c * om
            ss += out_c * os_

    # Stage 6: Compact invertible backward pass (ZERO edge lists)
    for idx in range(ncomp):
        other = 1 if ncomp == 1 else _conv(pref[idx], suff[idx + 1], mcap)
        bm = cmasks[idx]
        allowed = 0
        while bm:
            lsb = bm & -bm
            hi = m_rem - (lsb.bit_length() - 1)
            bm ^= lsb
            if hi >= 0 and (other & ((1 << hi + 1) - (1 << max(0, hi - out_c)))):
                allowed |= lsb

        k, lws, smeta, fwd = cdata[idx]
        live = {0: allowed}
        for step in range(k - 1, -1, -1):
            w_i = lws[step]
            lo_i, hi_i, badd, vsub = smeta[step]
            fg = fwd[step].get
            mn, mx = w_i + 1, -1
            nlv = {}
            ng = nlv.get
            lo_off = badd - lo_i * vsub
            vals = range(lo_i, hi_i + 1)
            for ns, nm in live.items():
                p = ns - lo_off
                for val in vals:
                    if (fp := fg(p)) and (vp := fp & (nm >> val)):
                        if step:
                            nlv[p] = ng(p, 0) | vp
                        if val < mn:
                            mn = val
                        if val > mx:
                            mx = val
                    p += vsub
            if mn == w_i:
                sm += w_i
            elif not mx:
                ss += w_i
            live = nlv

    return sm, ss


def solve_bytes(data):
    t = data.split()
    if not t:
        return b""
    p = 1
    out = []
    for _ in range(int(t[0])):
        r = int(t[p])
        sm, ss = solve_board(r, int(t[p + 1]), int(t[p + 2]), t[p + 3:p + 3 + r])
        p += 3 + r
        out.append(f"{sm} {ss}")
    return ("\n".join(out) + "\n").encode()


if __name__ == "__main__":
    id_ = posix.environ.get(b"MAKEFUN_INPUT_DIR", b"/input")
    od = posix.environ.get(b"MAKEFUN_OUTPUT_DIR", b"/output")
    try:
        es = posix.listdir(id_)
    except OSError:
        posix.write(1, solve_bytes(posix.read(0, 1 << 20)))
        posix._exit(0)
    if es:
        f = min([e for e in es if e.endswith(b".in")] or es)
        res = solve_bytes(posix.read(posix.open(id_ + b"/" + f, 0), 1 << 20))
        out = od + b"/" + (f[:-3] if f.endswith(b".in") else f) + b".out"
        fl = posix.O_WRONLY | posix.O_CREAT | posix.O_TRUNC
        try:
            fd = posix.open(out, fl, 420)
        except FileNotFoundError:
            import os
            os.makedirs(od, exist_ok=True)
            fd = posix.open(out, fl, 420)
        posix.write(fd, res)
    posix._exit(0)
