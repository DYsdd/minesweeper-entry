import os

_NBR_CACHE = {}
_UNK_TRANS = bytes.maketrans(b"?012345678", b"1000000000")


def _get_nbrs(rows, cols):
    key = (rows, cols)
    nbrs = _NBR_CACHE.get(key)
    if nbrs is not None:
        return nbrs
    n = rows * cols
    full = (1 << n) - 1
    cm = [3 << (cols - 2)] + [7 << (cols - 2 - c) for c in range(1, cols - 1)] + [3]
    tri = [(m << (2 * cols)) | (m << cols) | m for m in cm]
    res = [0] * n
    bit = 1 << (n - 1)
    for r in range(rows - 1):
        sh = (rows - 2 - r) * cols
        base = r * cols
        for c in range(cols):
            res[base + c] = ((tri[c] << sh) & full) ^ bit
            bit >>= 1
    base = (rows - 1) * cols
    for c in range(cols):
        res[base + c] = (tri[c] >> cols) ^ bit
        bit >>= 1
    nbrs = tuple(res)
    _NBR_CACHE[key] = nbrs
    return nbrs


def _conv(a, b, cap):
    out = 0
    while b:
        lsb = b & -b
        out |= (a << (lsb.bit_length() - 1)) & cap
        b ^= lsb
    return out


def solve_board(rows, cols, total_mines, grid):
    raw = b"".join(grid)
    unk_mask = int(raw.translate(_UNK_TRANS), 2)
    if not unk_mask:
        return 0, 0
    if not total_mines:
        return 0, unk_mask.bit_count()
    unk_total = unk_mask.bit_count()
    if total_mines == unk_total:
        return unk_total, 0

    nbrs = _get_nbrs(rows, cols)
    sure_mines = sure_safe = 0
    m_rem = total_mines

    # Stage 0: settle '0' neighbors via C bytes.find, then build constraints
    z = raw.find(48)
    if z != -1:
        zn = 0
        while z != -1:
            zn |= nbrs[z]
            z = raw.find(48, z + 1)
        fs = unk_mask & zn
        if fs:
            sure_safe += fs.bit_count()
            unk_mask ^= fs
            if m_rem == unk_mask.bit_count():
                return sure_mines + m_rem, sure_safe

    cons = {}
    for ch, nm in zip(raw, nbrs):
        if ch < 57 and ch > 48:
            cm = nm & unk_mask
            if cm:
                cons[cm] = ch - 48

    # Stage 1: chained single-constraint propagation + 1-pass pairwise + cascade
    masks = []
    targets = []
    new_m = new_s = 0
    for cm, t in cons.items():
        if t == 0:
            new_s |= cm
        elif t == cm.bit_count():
            new_m |= cm
        else:
            masks.append(cm)
            targets.append(t)

    pair_done = False
    while True:
        did_single = False
        while new_m or new_s:
            did_single = True
            if new_m:
                mc = new_m.bit_count()
                sure_mines += mc
                m_rem -= mc
                unk_mask ^= new_m
            if new_s:
                sure_safe += new_s.bit_count()
                unk_mask ^= new_s
            if m_rem == 0:
                return sure_mines, sure_safe + unk_mask.bit_count()
            ru = unk_mask.bit_count()
            if m_rem == ru:
                return sure_mines + ru, sure_safe
            touched = new_m | new_s
            nxt_m = nxt_s = 0
            nm_l = []
            nt_l = []
            nm_a = nm_l.append
            nt_a = nt_l.append
            for cm, t in zip(masks, targets):
                if cm & touched:
                    if new_m:
                        hit = cm & new_m
                        if hit:
                            t -= hit.bit_count()
                    cm &= unk_mask
                    if not cm:
                        continue
                    if t == 0:
                        nxt_s |= cm
                        continue
                    if t == cm.bit_count():
                        nxt_m |= cm
                        continue
                nm_a(cm)
                nt_a(t)
            masks, targets = nm_l, nt_l
            new_m, new_s = nxt_m, nxt_s

        if did_single:
            cons = dict(zip(masks, targets))
            masks = list(cons)
            targets = list(cons.values())
        num_c = len(masks)
        if num_c <= 1:
            if num_c == 1:
                unk_mask ^= masks[0]
                m_rem -= targets[0]
            masks = []
            break
        if pair_done:
            break
        pair_done = True

        cnts = [m.bit_count() for m in masks]
        suff_u = [0] * num_c
        u = 0
        for i in range(num_c - 1, -1, -1):
            suff_u[i] = u
            u |= masks[i]

        updated = False
        for i in range(num_c):
            mA = masks[i]
            if not mA or not (mA & suff_u[i]):
                continue
            tA = targets[i]
            cA = cnts[i]
            loA = mA & -mA
            for j in range(i + 1, num_c):
                mB = masks[j]
                if not (inter := mA & mB):
                    if suff_u[j] < loA:
                        break
                    continue
                tB = targets[j]
                if inter == mA:
                    dm = mB ^ mA
                    dt = tB - tA
                    dc = cnts[j] - cA
                    if dt == 0:
                        new_s |= dm
                        masks[j] = 0
                    elif dt == dc:
                        new_m |= dm
                        masks[j] = 0
                    else:
                        masks[j] = dm
                        targets[j] = dt
                        cnts[j] = dc
                    updated = True
                elif inter == mB:
                    dm = mA ^ mB
                    dt = tA - tB
                    dc = cA - cnts[j]
                    if dt == 0:
                        new_s |= dm
                        masks[i] = 0
                        updated = True
                        break
                    elif dt == dc:
                        new_m |= dm
                        masks[i] = 0
                        updated = True
                        break
                    else:
                        mA = dm
                        tA = dt
                        cA = dc
                        loA = mA & -mA
                        masks[i] = mA
                        targets[i] = tA
                        cnts[i] = cA
                        updated = True
                elif tA != tB:
                    diff = tA - tB
                    if diff > 0:
                        ao = mA ^ inter
                        if diff == ao.bit_count():
                            new_m |= ao
                            new_s |= mB ^ inter
                            updated = True
                    else:
                        bo = mB ^ inter
                        if -diff == bo.bit_count():
                            new_m |= bo
                            new_s |= mA ^ inter
                            updated = True
        if not updated:
            break
        cons = {cm: t for cm, t in zip(masks, targets) if cm}
        masks = list(cons)
        targets = list(cons.values())

    if not masks:
        outside = unk_mask.bit_count()
        if outside:
            if m_rem == 0:
                sure_safe += outside
            elif m_rem == outside:
                sure_mines += outside
        return sure_mines, sure_safe

    # Stage 2: active-cell signature twin grouping + private variable elimination
    num_cons = len(masks)
    sigs = [0] * (rows * cols + 1)
    act_cells = []
    ac_app = act_cells.append
    for ci, m in enumerate(masks):
        bit = 1 << ci
        while m:
            lsb = m & -m
            bl = lsb.bit_length()
            prev = sigs[bl]
            if not prev:
                ac_app(bl)
            sigs[bl] = prev | bit
            m ^= lsb

    outside_count = unk_mask.bit_count() - len(act_cells)
    sig_w = {}
    sw_get = sig_w.get
    for bl in act_cells:
        s = sigs[bl]
        sig_w[s] = sw_get(s, 0) + 1

    priv_w = [0] * num_cons
    shared_ws = []
    c_to_vars = [[] for _ in range(num_cons)]
    v_to_cs = []
    for sig, w in sig_w.items():
        if (sig & (sig - 1)) == 0:
            priv_w[sig.bit_length() - 1] = w
        else:
            v = len(shared_ws)
            shared_ws.append(w)
            vcs = []
            sv = sig
            while sv:
                lsb = sv & -sv
                ci = lsb.bit_length() - 1
                c_to_vars[ci].append(v)
                vcs.append(ci)
                sv ^= lsb
            v_to_cs.append(vcs)

    for ci in range(num_cons):
        if not c_to_vars[ci]:
            w = priv_w[ci]
            t = targets[ci]
            if t == 0:
                sure_safe += w
            elif t == w:
                sure_mines += w
                m_rem -= w
            else:
                m_rem -= t
            priv_w[ci] = 0

    num_vars = len(shared_ws)
    if num_vars == 0:
        if outside_count:
            if m_rem == 0:
                sure_safe += outside_count
            elif m_rem == outside_count:
                sure_mines += outside_count
        return sure_mines, sure_safe

    # Stage 3 + 4: BFS components + compact SWAR Bit-Parallel Frontier DP
    vis_v = [False] * num_vars
    c_local = [-1] * num_cons
    m_cap_mask = (1 << (m_rem + 1)) - 1
    comp_data = []
    comp_mine_masks = []

    for seed in range(num_vars):
        if vis_v[seed]:
            continue
        comp_v = [seed]
        vis_v[seed] = True
        comp_c = []
        head = 0
        while head < len(comp_v):
            cv = comp_v[head]
            head += 1
            for ci in v_to_cs[cv]:
                if c_local[ci] == -1:
                    c_local[ci] = len(comp_c)
                    comp_c.append(ci)
                    for nv in c_to_vars[ci]:
                        if not vis_v[nv]:
                            vis_v[nv] = True
                            comp_v.append(nv)

        k = len(comp_v)
        mc = len(comp_c)
        if k == 1:
            w0 = shared_ws[comp_v[0]]
            lo = 0
            hi = w0
            tot_t = 0
            for ci in comp_c:
                t = targets[ci]
                pw = priv_w[ci]
                tot_t += t
                if t < hi:
                    hi = t
                if t - pw > lo:
                    lo = t - pw
            cm_mask = 0
            coeff = 1 - mc
            for val in range(lo, hi + 1):
                mk = tot_t + coeff * val
                if 0 <= mk <= m_rem:
                    cm_mask |= 1 << mk
            comp_mine_masks.append(cm_mask)
            comp_data.append((0, w0, lo, hi, tot_t, coeff, comp_c))
            continue

        loc_ws = [shared_ws[v] for v in comp_v]
        loc_v_cs = [[c_local[ci] for ci in v_to_cs[v]] for v in comp_v]
        loc_c_target = [targets[ci] for ci in comp_c]
        loc_priv = [priv_w[ci] for ci in comp_c]
        first = [k] * mc
        last = [-1] * mc
        rem_cap = loc_priv[:]
        for step in range(k):
            w = loc_ws[step]
            for lc in loc_v_cs[step]:
                if step < first[lc]:
                    first[lc] = step
                if step > last[lc]:
                    last[lc] = step
                rem_cap[lc] += w

        slot_end = []
        c_shift = [0] * mc
        for lc in range(mc):
            f_step = first[lc]
            l_step = last[lc]
            if f_step == l_step:
                c_shift[lc] = -1
                continue
            for si in range(len(slot_end)):
                if slot_end[si] < f_step:
                    slot_end[si] = l_step
                    c_shift[lc] = si * 4
                    break
            else:
                c_shift[lc] = len(slot_end) * 4
                slot_end.append(l_step)

        cur_dp = {0: 1}
        all_edges = [None] * k
        step_privs = [None] * k
        fwd = [cur_dp]

        for step in range(k):
            w = loc_ws[step]
            lo_init = 0
            hi_init = w
            base_add = val_sub = ex_sub = ex_mask = cap_pack = clear_mask = 0
            close_priv = []
            single_priv = []
            sp_sum = 0
            forced_sh = -1
            for lc in loc_v_cs[step]:
                rem_cap[lc] -= w
                cap_after = rem_cap[lc]
                sh = c_shift[lc]
                pw = loc_priv[lc]
                if first[lc] == step:
                    t = loc_c_target[lc]
                    if t < hi_init:
                        hi_init = t
                    nv = t - cap_after
                    if nv > lo_init:
                        lo_init = nv
                    if last[lc] > step:
                        base_add += t << sh
                        val_sub += 1 << sh
                    elif pw:
                        single_priv.append((t, pw))
                        sp_sum += t
                else:
                    bsh = 1 << sh
                    ex_sub += bsh
                    ex_mask |= 15 << sh
                    if last[lc] == step:
                        if pw == 0:
                            forced_sh = sh
                            val_sub += bsh
                        else:
                            cap_pack |= pw << sh
                            clear_mask |= 15 << sh
                            close_priv.append((sh, pw))
                    else:
                        cap_pack |= cap_after << sh
                        val_sub += bsh

            G = ex_sub << 3
            cap_g = cap_pack | G
            keep_mask = ~clear_mask
            n_ps = len(close_priv) + len(single_priv)
            coeff_m = 1 - n_ps
            step_privs[step] = (close_priv, single_priv)
            nxt_dp = {}
            nxt_get = nxt_dp.get
            edges = []
            e_app = edges.append

            if forced_sh >= 0:
                for state, fmask in cur_dp.items():
                    val = (state >> forced_sh) & 15
                    if lo_init <= val <= hi_init:
                        rem = (state & ex_mask) - val * ex_sub
                        if not (rem & G) and ((cap_g - rem) & G) == G:
                            if n_ps:
                                cp_sum = sp_sum
                                for sh, _ in close_priv:
                                    cp_sum += (state >> sh) & 15
                                add_m = cp_sum + coeff_m * val
                                ns = (state & keep_mask) + base_add - val * val_sub
                            else:
                                add_m = val
                                ns = state + base_add - val * val_sub
                            nxt_dp[ns] = nxt_get(ns, 0) | (fmask << add_m)
                            e_app((state, ns, val, add_m))
            else:
                vals = range(lo_init, hi_init + 1)
                for state, fmask in cur_dp.items():
                    if n_ps:
                        cp_sum = sp_sum
                        for sh, _ in close_priv:
                            cp_sum += (state >> sh) & 15
                        base_s = (state & keep_mask) + base_add
                    else:
                        base_s = state + base_add
                    st_ex = state & ex_mask
                    for val in vals:
                        if ex_sub:
                            rem = st_ex - val * ex_sub
                            if rem & G:
                                break
                            if ((cap_g - rem) & G) != G:
                                continue
                        add_m = (cp_sum + coeff_m * val) if n_ps else val
                        ns = base_s - val * val_sub
                        nxt_dp[ns] = nxt_get(ns, 0) | (fmask << add_m)
                        e_app((state, ns, val, add_m))
            cur_dp = nxt_dp
            fwd.append(cur_dp)
            all_edges[step] = edges

        raw_bm = cur_dp.get(0, 0)
        comp_mine_masks.append(raw_bm & m_cap_mask)
        comp_data.append((1, k, loc_ws, step_privs, all_edges, fwd, raw_bm))

    # Stage 5: Global M combination + O(1) bitwise outside-cell settlement
    num_comp = len(comp_mine_masks)
    if num_comp == 1:
        all_comp_bm = comp_mine_masks[0]
        others = [1]
    else:
        pref = [1] * (num_comp + 1)
        for i in range(num_comp):
            pref[i + 1] = _conv(pref[i], comp_mine_masks[i], m_cap_mask)
        suff = [1] * (num_comp + 1)
        for i in range(num_comp - 1, -1, -1):
            suff[i] = _conv(suff[i + 1], comp_mine_masks[i], m_cap_mask)
        all_comp_bm = pref[num_comp]
        others = [_conv(pref[i], suff[i + 1], m_cap_mask) for i in range(num_comp)]

    if outside_count:
        lo_m = m_rem - outside_count
        out_m = m_rem > 0 and bool(
            (all_comp_bm >> (lo_m if lo_m > 0 else 0))
            & ((1 << (m_rem if m_rem < outside_count else outside_count)) - 1)
        )
        lo_s = lo_m + 1
        out_s = bool(
            (all_comp_bm >> (lo_s if lo_s > 0 else 0))
            & ((1 << (m_rem + 1 if m_rem + 1 < outside_count else outside_count)) - 1)
        )
        if out_m and not out_s:
            sure_mines += outside_count
        elif out_s and not out_m:
            sure_safe += outside_count

    # Stage 6: Compact edge-recorded backward pass with hoisted unres fast path
    for idx in range(num_comp):
        other = others[idx]
        bm = comp_mine_masks[idx]
        allowed = 0
        while bm:
            lsb = bm & -bm
            mk = lsb.bit_length() - 1
            bm ^= lsb
            hi = m_rem - mk
            if hi < 0:
                continue
            lo = hi - outside_count
            if lo < 0:
                lo = 0
            if (other >> lo) & ((1 << (hi - lo + 1)) - 1):
                allowed |= lsb

        entry = comp_data[idx]
        if entry[0] == 0:
            _, w0, lo, hi, tot_t, coeff, comp_c = entry
            min_v = w0 + 1
            max_v = -1
            for val in range(lo, hi + 1):
                mk = tot_t + coeff * val
                if 0 <= mk <= m_rem and ((allowed >> mk) & 1):
                    if val < min_v:
                        min_v = val
                    if val > max_v:
                        max_v = val
            if min_v <= max_v:
                if min_v == w0:
                    sure_mines += w0
                elif max_v == 0:
                    sure_safe += w0
                for ci in comp_c:
                    pw = priv_w[ci]
                    if pw:
                        t = targets[ci]
                        if t - max_v == pw:
                            sure_mines += pw
                        elif t - min_v == 0:
                            sure_safe += pw
            continue

        _, k, loc_ws, step_privs, all_edges, fwd, raw_bm = entry
        unres = (allowed == raw_bm)
        live = {0} if unres else {0: allowed}
        for step in range(k - 1, -1, -1):
            w_i = loc_ws[step]
            close_priv, single_priv = step_privs[step]
            min_v = w_i + 1
            max_v = -1
            if unres:
                nxt_live = set()
                nl_add = nxt_live.add
                if not close_priv:
                    for state, ns, val, _ in all_edges[step]:
                        if ns in live:
                            if step:
                                nl_add(state)
                            if val < min_v:
                                min_v = val
                            if val > max_v:
                                max_v = val
                else:
                    cp_m = cp_s = 0
                    for state, ns, val, _ in all_edges[step]:
                        if ns in live:
                            if step:
                                nl_add(state)
                            if val < min_v:
                                min_v = val
                            if val > max_v:
                                max_v = val
                            b = 1
                            for sh, pw in close_priv:
                                pv = ((state >> sh) & 15) - val
                                if pv:
                                    cp_m |= b
                                if pv < pw:
                                    cp_s |= b
                                b <<= 1
            else:
                nxt_live = {}
                nl_get = nxt_live.get
                l_get = live.get
                f_cur = fwd[step]
                cp_m = cp_s = 0
                for state, ns, val, add_m in all_edges[step]:
                    nm = l_get(ns)
                    if not nm:
                        continue
                    vp = f_cur[state] & (nm >> add_m)
                    if not vp:
                        continue
                    if step:
                        nxt_live[state] = nl_get(state, 0) | vp
                    if val < min_v:
                        min_v = val
                    if val > max_v:
                        max_v = val
                    if close_priv:
                        b = 1
                        for sh, pw in close_priv:
                            pv = ((state >> sh) & 15) - val
                            if pv:
                                cp_m |= b
                            if pv < pw:
                                cp_s |= b
                            b <<= 1
            if min_v <= max_v:
                if min_v == w_i:
                    sure_mines += w_i
                elif max_v == 0:
                    sure_safe += w_i
                if single_priv:
                    for t, pw in single_priv:
                        if t - max_v == pw:
                            sure_mines += pw
                        elif t - min_v == 0:
                            sure_safe += pw
                if close_priv:
                    b = 1
                    for _, pw in close_priv:
                        if (cp_m & b) and not (cp_s & b):
                            sure_mines += pw
                        elif (cp_s & b) and not (cp_m & b):
                            sure_safe += pw
                        b <<= 1
            live = nxt_live

    return sure_mines, sure_safe


def solve_bytes(data):
    tokens = data.split()
    if not tokens:
        return b""
    t = int(tokens[0])
    pos = 1
    out = []
    for _ in range(t):
        r = int(tokens[pos])
        c = int(tokens[pos + 1])
        m = int(tokens[pos + 2])
        pos += 3
        sm, ss = solve_board(r, c, m, tokens[pos:pos + r])
        pos += r
        out.append(f"{sm} {ss}")
    return ("\n".join(out) + "\n").encode()


def main():
    in_dir = os.environ.get("MAKEFUN_INPUT_DIR", "/input")
    out_dir = os.environ.get("MAKEFUN_OUTPUT_DIR", "/output")
    try:
        entries = os.listdir(in_dir)
    except OSError:
        import sys
        sys.stdout.buffer.write(solve_bytes(sys.stdin.buffer.read()))
        return
    in_file = None
    for name in entries:
        if name.endswith(".in") and (in_file is None or name < in_file):
            in_file = name
    if in_file is None:
        if not entries:
            return
        in_file = min(entries)
    stem = in_file[:-3] if in_file.endswith(".in") else in_file
    with open(in_dir + "/" + in_file, "rb") as f:
        data = f.read()
    res = solve_bytes(data)
    out_path = out_dir + "/" + stem + ".out"
    try:
        with open(out_path, "wb") as f:
            f.write(res)
    except FileNotFoundError:
        os.makedirs(out_dir, exist_ok=True)
        with open(out_path, "wb") as f:
            f.write(res)
    os._exit(0)


if __name__ == "__main__":
    main()
