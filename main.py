import posix

_U = bytes.maketrans(b"~?012345678", b"01000000000")


def solve(data):
    tok = data.split()
    p = 1
    out = []
    for _ in range(int(tok[0])):
        r, c, m = map(int, tok[p:p + 3])
        raw = b"~".join(tok[p + 3:(p := p + 3 + r)])
        s = c + 1
        n = len(raw)
        u = int(raw.translate(_U), 2) << s + 2
        K = 7 | 7 << s | 7 << s + s
        cons = {cm: ch - 48 for i, ch in enumerate(raw) if ch < 60 and (cm := (K << n - i) & u)}
        sm = ss = pp = 0
        while True:
            nm = ns = 0
            for cm, t in cons.items():
                if not t:
                    ns |= cm
                elif t == cm.bit_count():
                    nm |= cm
            if not (td := nm | ns):
                if pp:
                    break
                pp = 1
                its = sorted((t, cm) for cm, t in cons.items())
                while its:
                    t1, m1 = its.pop(0)
                    for t2, m2 in its:
                        if it := m1 & m2:
                            if (d := t2 - t1) == (a := m2 ^ it).bit_count():
                                nm |= a
                                ns |= m1 ^ it
                            elif it == m1:
                                cons.pop(m2, 0)
                                cons[a] = d
                if not (td := nm | ns):
                    continue
            u ^= td
            sm += (mc := nm.bit_count())
            m -= mc
            ss += ns.bit_count()
            cons = {x: t - (cm & nm).bit_count() for cm, t in cons.items() if (x := cm & u)}

        C, b, sigs = 0, 1, {}
        for cm, t in cons.items():
            C |= (cm.bit_count() * 16 - t * 15) * b
            while cm:
                l = cm & -cm
                sigs[l] = sigs.get(l, 0) | b
                cm ^= l
            b <<= 8

        out_c = u.bit_count() - len(sigs)
        sw = {}
        for x in sigs.values():
            sw[x] = sw.get(x, 0) + 1

        rem = list(sw.items())
        op, dp, smeta = 0, {0: 1}, []
        while rem:
            q = [rem.pop(0)]
            for E, w in q:
                rem = [y for y in rem if not (y[0] & E) or q.append(y)]
                bo = (C & (E & ~op) * 255) - (w * E << 4)
                op |= E
                G, sd, rg = E * 136, E * 15, range(w + 1)
                ndp = {}
                for st, fm in dp.items():
                    ns_ = st + bo
                    for val in rg:
                        if not (ns_ & G):
                            ndp[ns_] = ndp.get(ns_, 0) | (fm << val)
                        ns_ += sd
                smeta.append((w, rg, bo, sd, dp))
                dp = ndp

        allw = dp[0] & ((1 << m + 1) - (1 << max(0, lo := m - out_c)))
        ss += out_c * (allw == 1 << m)
        sm += out_c * (lo >= 0 and allw == 1 << lo)

        live = {0: allw}
        for wi, rg, bo, sd, fw in reversed(smeta):
            seen, nlv = 0, {}
            for ns_, nm_ in live.items():
                p_ = ns_ - bo
                for val in rg:
                    if vp := fw.get(p_, 0) & (nm_ >> val):
                        nlv[p_] = nlv.get(p_, 0) | vp
                        seen |= 1 << val
                    p_ -= sd
            ss += wi * (seen == 1)
            sm += wi * (seen == 1 << wi)
            live = nlv
        out.append(f"{sm} {ss}")
    return ("\n".join(out) + "\n").encode()


if __name__ == "__main__":
    g = posix.environ.get
    d = g(b"MAKEFUN_INPUT_DIR", b"/input")
    try:
        f = max(posix.listdir(d))
        i = posix.open(d + b"/" + f, 0)
        o = posix.open(g(b"MAKEFUN_OUTPUT_DIR", b"/output") + b"/" + f[:-3] + b".out", posix.O_WRONLY | posix.O_CREAT | posix.O_TRUNC, 420)
    except OSError:
        i, o = 0, 1
    posix.write(o, solve(posix.read(i, 1048576)))
    posix._exit(0)
