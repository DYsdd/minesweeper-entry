import os
import sys

_NBR_CACHE = {}
_UNK_TRANS = str.maketrans("?012345678", "1000000000")
_BIT_IDX = {1 << i: i for i in range(145)}


def _get_nbrs(rows, cols):
    key = (rows, cols)
    nbrs = _NBR_CACHE.get(key)
    if nbrs is not None:
        return nbrs
    res = [0] * (rows * cols)
    for r in range(rows):
        r0 = r - 1 if r > 0 else 0
        r1 = r + 1 if r + 1 < rows else rows - 1
        base = r * cols
        for c in range(cols):
            c0 = c - 1 if c > 0 else 0
            c1 = c + 1 if c + 1 < cols else cols - 1
            row_bits = ((1 << (c1 - c0 + 1)) - 1) << c0
            nm = 0
            for nr in range(r0, r1 + 1):
                nm |= row_bits << (nr * cols)
            idx = base + c
            res[idx] = nm ^ (1 << idx)
    nbrs = tuple(res)
    _NBR_CACHE[key] = nbrs
    return nbrs


def solve_board(rows, cols, total_mines, grid):
    n = rows * cols
    s = "".join(grid)
    unk_mask = int(s.translate(_UNK_TRANS)[::-1], 2)

    if unk_mask == 0:
        return 0, 0
    if total_mines == 0:
        return 0, unk_mask.bit_count()
    unk_total = unk_mask.bit_count()
    if total_mines == unk_total:
        return unk_total, 0

    nbrs = _get_nbrs(rows, cols)
    zero_nbrs = 0
    raw_digits = []
    for idx, ch in enumerate(s):
        if ch != '?':
            if ch == '0':
                zero_nbrs |= nbrs[idx]
            else:
                raw_digits.append((nbrs[idx], ord(ch) - 48))

    sure_mines = 0
    sure_safe = 0
    m_rem = total_mines

    # Immediately settle all neighbors of revealed '0' cells
    if zero_nbrs:
        forced_safe = unk_mask & zero_nbrs
        if forced_safe:
            sure_safe += forced_safe.bit_count()
            unk_mask ^= forced_safe

    # Build deduplicated active constraints: mask -> target
    cons = {}
    for nm, d in raw_digits:
        cm = nm & unk_mask
        if cm:
            cons[cm] = d

    # Stage 1: Iterative single-constraint + flat-list bidirectional pairwise deduction
    bit_idx = _BIT_IDX
    changed = True
    while changed and cons:
        changed = False
        new_mines = 0
        new_safe = 0

        for cm, t in cons.items():
            if t == 0:
                new_safe |= cm
            elif t == cm.bit_count():
                new_mines |= cm

        if new_mines or new_safe:
            changed = True
            if new_mines:
                mcnt = new_mines.bit_count()
                sure_mines += mcnt
                m_rem -= mcnt
                unk_mask ^= new_mines
            if new_safe:
                sure_safe += new_safe.bit_count()
                unk_mask ^= new_safe
            if m_rem == 0:
                return sure_mines, sure_safe + unk_mask.bit_count()
            rem_u = unk_mask.bit_count()
            if m_rem == rem_u:
                return sure_mines + rem_u, sure_safe
            nxt_cons = {}
            for cm, t in cons.items():
                if new_mines:
                    hit = cm & new_mines
                    if hit:
                        t -= hit.bit_count()
                ncm = cm & unk_mask
                if ncm:
                    nxt_cons[ncm] = t
            cons = nxt_cons
            continue

        num_c = len(cons)
        if num_c == 1:
            (cm, t), = cons.items()
            unk_mask ^= cm
            m_rem -= t
            cons = {}
            break

        # Flat-list bidirectional pairwise subset and overlap deduction (no sort!)
        masks = list(cons.keys())
        targets = list(cons.values())
        updated = False
        for i in range(num_c):
            mA = masks[i]
            if not mA:
                continue
            tA = targets[i]
            for j in range(i + 1, num_c):
                mB = masks[j]
                inter = mA & mB
                if not inter:
                    continue
                tB = targets[j]
                if inter == mA:
                    diff_m = mB ^ mA
                    diff_t = tB - tA
                    if diff_t == 0:
                        new_safe |= diff_m
                        masks[j] = 0
                    elif diff_t == diff_m.bit_count():
                        new_mines |= diff_m
                        masks[j] = 0
                    else:
                        masks[j] = diff_m
                        targets[j] = diff_t
                    updated = True
                elif inter == mB:
                    diff_m = mA ^ mB
                    diff_t = tA - tB
                    if diff_t == 0:
                        new_safe |= diff_m
                        masks[i] = 0
                        updated = True
                        break
                    elif diff_t == diff_m.bit_count():
                        new_mines |= diff_m
                        masks[i] = 0
                        updated = True
                        break
                    else:
                        mA = diff_m
                        tA = diff_t
                        masks[i] = mA
                        targets[i] = tA
                        updated = True
                elif tA != tB:
                    diff = tA - tB
                    if diff > 0:
                        a_only = mA ^ inter
                        if diff == a_only.bit_count():
                            new_mines |= a_only
                            new_safe |= mB ^ inter
                            updated = True
                    else:
                        b_only = mB ^ inter
                        if -diff == b_only.bit_count():
                            new_mines |= b_only
                            new_safe |= mA ^ inter
                            updated = True

        if updated:
            changed = True
            if new_mines:
                mcnt = new_mines.bit_count()
                sure_mines += mcnt
                m_rem -= mcnt
                unk_mask ^= new_mines
            if new_safe:
                sure_safe += new_safe.bit_count()
                unk_mask ^= new_safe
            if m_rem == 0:
                return sure_mines, sure_safe + unk_mask.bit_count()
            rem_u = unk_mask.bit_count()
            if m_rem == rem_u:
                return sure_mines + rem_u, sure_safe
            nxt_cons = {}
            for ci in range(num_c):
                cm = masks[ci]
                if not cm:
                    continue
                t = targets[ci]
                if new_mines:
                    hit = cm & new_mines
                    if hit:
                        t -= hit.bit_count()
                ncm = cm & unk_mask
                if ncm:
                    nxt_cons[ncm] = t
            cons = nxt_cons

    # Stage 2: Bitmask Partition Refinement Twin Merging + Single-Twin Elimination
    blocks = None
    all_active = 0

    while cons:
        num_cons = len(cons)
        if num_cons == 1:
            (cm, t), = cons.items()
            unk_mask ^= cm
            m_rem -= t
            cons = {}
            break

        c_masks = list(cons.keys())
        c_targets = list(cons.values())
        all_active = 0
        for cm in c_masks:
            all_active |= cm

        blocks = [(all_active, 0)]
        for ci in range(num_cons):
            cm = c_masks[ci]
            bit = 1 << ci
            nxt_blocks = []
            app = nxt_blocks.append
            for bm, sig in blocks:
                hit = bm & cm
                if not hit:
                    app((bm, sig))
                elif hit == bm:
                    app((bm, sig | bit))
                else:
                    app((hit, sig | bit))
                    app((bm ^ hit, sig))
            blocks = nxt_blocks

        block_set = {bm for bm, _ in blocks}
        elim_mask = 0
        elim_vals = []
        seen_twin = set()
        for ci in range(num_cons):
            cm = c_masks[ci]
            if cm in block_set and cm not in seen_twin:
                seen_twin.add(cm)
                w = cm.bit_count()
                elim_mask |= cm
                elim_vals.append((cm, c_targets[ci], w))

        if not elim_vals:
            break

        unk_mask ^= elim_mask
        for tmask, t, w in elim_vals:
            if t == 0:
                sure_safe += w
            elif t == w:
                sure_mines += w
                m_rem -= w
            else:
                m_rem -= t

        nxt_cons = {}
        for ci in range(num_cons):
            cm = c_masks[ci]
            ncm = cm & unk_mask
            if ncm:
                t = c_targets[ci]
                if cm & elim_mask:
                    for tmask, val, _ in elim_vals:
                        if cm & tmask:
                            t -= val
                nxt_cons[ncm] = t
        cons = nxt_cons

        # Single-constraint cleanup after elimination
        while cons:
            new_mines = 0
            new_safe = 0
            for cm, t in cons.items():
                if t == 0:
                    new_safe |= cm
                elif t == cm.bit_count():
                    new_mines |= cm
            if not new_mines and not new_safe:
                break
            if new_mines:
                mcnt = new_mines.bit_count()
                sure_mines += mcnt
                m_rem -= mcnt
                unk_mask ^= new_mines
            if new_safe:
                sure_safe += new_safe.bit_count()
                unk_mask ^= new_safe
            nxt_cons = {}
            for cm, t in cons.items():
                if new_mines:
                    hit = cm & new_mines
                    if hit:
                        t -= hit.bit_count()
                ncm = cm & unk_mask
                if ncm:
                    nxt_cons[ncm] = t
            cons = nxt_cons

    if not cons:
        outside_count = unk_mask.bit_count()
        if outside_count > 0:
            if m_rem == 0:
                sure_safe += outside_count
            elif m_rem == outside_count:
                sure_mines += outside_count
        return sure_mines, sure_safe

    outside_count = (unk_mask & ~all_active).bit_count()

    # Reuse blocks and c_targets directly from Stage 2!
    num_vars = len(blocks)
    var_ws = [bm.bit_count() for bm, _ in blocks]

    c_to_vars = [[] for _ in range(num_cons)]
    v_to_cs = [[] for _ in range(num_vars)]
    for v in range(num_vars):
        sv = blocks[v][1]
        vcs = v_to_cs[v]
        while sv:
            lsb = sv & -sv
            ci = bit_idx[lsb]
            c_to_vars[ci].append(v)
            vcs.append(ci)
            sv ^= lsb

    # Stage 3: Connected components of twin variables & constraints
    vis_v = [False] * num_vars
    vis_c = [False] * num_cons
    components = []
    for v in range(num_vars):
        if vis_v[v]:
            continue
        comp_v = []
        comp_c = []
        stack = [v]
        vis_v[v] = True
        while stack:
            cv = stack.pop()
            comp_v.append(cv)
            for ci in v_to_cs[cv]:
                if not vis_c[ci]:
                    vis_c[ci] = True
                    comp_c.append(ci)
                    for nv in c_to_vars[ci]:
                        if not vis_v[nv]:
                            vis_v[nv] = True
                            stack.append(nv)
        components.append((comp_v, comp_c))

    m_cap_mask = (1 << (m_rem + 1)) - 1

    # Stage 4: Closed-form mc==2 fast path + Fast Min-Frontier Forward Bitmask DP
    comp_dp_data = []
    comp_mine_masks = []

    for comp_v, comp_c in components:
        k = len(comp_v)
        mc = len(comp_c)

        # O(1) closed-form fast path for 2-constraint, 3-twin-variable components
        if mc == 2 and k == 3:
            c0, c1 = comp_c[0], comp_c[1]
            t0, t1 = c_targets[c0], c_targets[c1]
            w0 = w1 = w2 = 0
            valid_shape = True
            for v in comp_v:
                vcs = v_to_cs[v]
                if len(vcs) == 2:
                    w1 = var_ws[v]
                elif vcs[0] == c0:
                    w0 = var_ws[v]
                elif vcs[0] == c1:
                    w2 = var_ws[v]
                else:
                    valid_shape = False
                    break
            if valid_shape and w0 and w1 and w2:
                lo1 = 0
                a = t0 - w0
                if a > lo1:
                    lo1 = a
                a = t1 - w2
                if a > lo1:
                    lo1 = a
                a = t0 + t1 - m_rem
                if a > lo1:
                    lo1 = a
                hi1 = w1
                if t0 < hi1:
                    hi1 = t0
                if t1 < hi1:
                    hi1 = t1
                cm_mask = ((1 << (hi1 - lo1 + 1)) - 1) << (t0 + t1 - hi1) if lo1 <= hi1 else 0
                comp_mine_masks.append(cm_mask)
                comp_dp_data.append((0, t0, t1, w0, w1, w2))
                continue

        c_local = {ci: idx for idx, ci in enumerate(comp_c)}
        loc_v_cs = [None] * k
        loc_v_deg = [0] * k
        loc_c_vars = [[] for _ in range(mc)]
        loc_c_cap = [0] * mc
        loc_c_vmask = [0] * mc
        loc_c_target = [c_targets[ci] for ci in comp_c]
        loc_ws = [var_ws[v] for v in comp_v]
        comp_total_cells = 0

        for vi in range(k):
            w = loc_ws[vi]
            comp_total_cells += w
            vbit = 1 << vi
            lcs = [c_local[ci] for ci in v_to_cs[comp_v[vi]]]
            loc_v_cs[vi] = lcs
            loc_v_deg[vi] = len(lcs)
            for lc in lcs:
                loc_c_vars[lc].append(vi)
                loc_c_cap[lc] += w
                loc_c_vmask[lc] |= vbit

        if k <= 4 or mc <= 3:
            order = list(range(k))
        else:
            unplaced = (1 << k) - 1
            c_rem_vars = [len(vs) for vs in loc_c_vars]
            open_deg = [0] * k
            close_deg = [0] * k
            c_opened = [False] * mc
            cand_mask = 0
            order = [0] * k

            best_start = 0
            best_sc = 1 << 30
            for vi in range(k):
                cdeg_sum = 0
                for lc in loc_v_cs[vi]:
                    cdeg_sum += c_rem_vars[lc]
                sc = (loc_v_deg[vi] << 16) + (cdeg_sum << 6) + loc_ws[vi]
                if sc < best_sc:
                    best_sc = sc
                    best_start = vi

            cur_v = best_start
            for step in range(k):
                order[step] = cur_v
                unplaced ^= 1 << cur_v
                for lc in loc_v_cs[cur_v]:
                    rem = c_rem_vars[lc] - 1
                    c_rem_vars[lc] = rem
                    if rem > 0:
                        if not c_opened[lc]:
                            c_opened[lc] = True
                            cand_mask |= loc_c_vmask[lc]
                            for u in loc_c_vars[lc]:
                                open_deg[u] += 1
                        if rem == 1:
                            last_bit = loc_c_vmask[lc] & unplaced
                            close_deg[bit_idx[last_bit]] += 1

                if not unplaced:
                    break

                cand = cand_mask & unplaced
                if not cand:
                    cand = unplaced

                best_v = -1
                best_score = 1 << 30
                tmp = cand
                while tmp:
                    lsb = tmp & -tmp
                    vi = bit_idx[lsb]
                    tmp ^= lsb
                    od = open_deg[vi]
                    cd = close_deg[vi]
                    delta = loc_v_deg[vi] - od - cd
                    sc = (delta << 16) - (cd << 8) - (od << 4) + loc_ws[vi]
                    if sc < best_score:
                        best_score = sc
                        best_v = vi
                        if delta < 0 and od == loc_v_deg[vi]:
                            break
                cur_v = best_v

        # Compute first[lc] and last[lc]
        first = [k] * mc
        last = [-1] * mc
        for step in range(k):
            for lc in loc_v_cs[order[step]]:
                if step < first[lc]:
                    first[lc] = step
                if step > last[lc]:
                    last[lc] = step

        # Interval graph slot coloring
        c_by_start = sorted(range(mc), key=first.__getitem__)
        slot_end = []
        c_shift = [0] * mc
        for lc in c_by_start:
            f_step = first[lc]
            l_step = last[lc]
            assigned = -1
            for si in range(len(slot_end)):
                if slot_end[si] < f_step:
                    assigned = si
                    slot_end[si] = l_step
                    break
            if assigned == -1:
                assigned = len(slot_end)
                slot_end.append(l_step)
            c_shift[lc] = assigned * 4

        # Build per-layer transition descriptors
        rem_cap = loc_c_cap[:]
        layers = [None] * k
        order_ws = [loc_ws[order[step]] for step in range(k)]
        for step in range(k):
            vi = order[step]
            w = loc_ws[vi]
            lo_init = 0
            hi_init = w
            base_add = 0
            val_sub = 0
            existing = []

            for lc in loc_v_cs[vi]:
                rem_cap[lc] -= w
                cap_after = rem_cap[lc]
                sh = c_shift[lc]
                if first[lc] == step:
                    t = loc_c_target[lc]
                    if t < hi_init:
                        hi_init = t
                    need_v = t - cap_after
                    if need_v > lo_init:
                        lo_init = need_v
                    if last[lc] > step:
                        base_add += t << sh
                        val_sub += 1 << sh
                else:
                    existing.append((sh, cap_after))
                    val_sub += 1 << sh

            layers[step] = (lo_init, hi_init, base_add, val_sub, tuple(existing))

        # Forward DP pass (fast paths for w==1, small existing, and no m_cap_mask when comp_total_cells <= m_rem)
        fwd = [None] * (k + 1)
        cur_dp = {0: 1}
        fwd[0] = cur_dp
        need_cap = comp_total_cells > m_rem

        for step in range(k):
            lo_init, hi_init, base_add, val_sub, existing = layers[step]
            w_i = order_ws[step]
            nxt_dp = {}
            nxt_get = nxt_dp.get
            nex = len(existing)

            if w_i == 1 and not need_cap:
                if nex == 0:
                    if lo_init <= hi_init:
                        for state, fmask in cur_dp.items():
                            base_s = state + base_add
                            if lo_init == 0:
                                nxt_dp[base_s] = nxt_get(base_s, 0) | fmask
                            if hi_init == 1:
                                ns = base_s - val_sub
                                nxt_dp[ns] = nxt_get(ns, 0) | (fmask << 1)
                elif nex == 1:
                    sh0, cap0 = existing[0]
                    for state, fmask in cur_dp.items():
                        rem0 = (state >> sh0) & 15
                        lo = lo_init
                        hi = hi_init
                        if rem0 < hi:
                            hi = rem0
                        nv = rem0 - cap0
                        if nv > lo:
                            lo = nv
                        if lo <= hi:
                            base_s = state + base_add
                            if lo == 0:
                                nxt_dp[base_s] = nxt_get(base_s, 0) | fmask
                            if hi == 1:
                                ns = base_s - val_sub
                                nxt_dp[ns] = nxt_get(ns, 0) | (fmask << 1)
                elif nex == 2:
                    (sh0, cap0), (sh1, cap1) = existing
                    for state, fmask in cur_dp.items():
                        lo = lo_init
                        hi = hi_init
                        rem0 = (state >> sh0) & 15
                        if rem0 < hi:
                            hi = rem0
                        nv = rem0 - cap0
                        if nv > lo:
                            lo = nv
                        rem1 = (state >> sh1) & 15
                        if rem1 < hi:
                            hi = rem1
                        nv = rem1 - cap1
                        if nv > lo:
                            lo = nv
                        if lo <= hi:
                            base_s = state + base_add
                            if lo == 0:
                                nxt_dp[base_s] = nxt_get(base_s, 0) | fmask
                            if hi == 1:
                                ns = base_s - val_sub
                                nxt_dp[ns] = nxt_get(ns, 0) | (fmask << 1)
                else:
                    for state, fmask in cur_dp.items():
                        lo = lo_init
                        hi = hi_init
                        for sh, cap_after in existing:
                            rem = (state >> sh) & 15
                            if rem < hi:
                                hi = rem
                            nv = rem - cap_after
                            if nv > lo:
                                lo = nv
                        if lo <= hi:
                            base_s = state + base_add
                            if lo == 0:
                                nxt_dp[base_s] = nxt_get(base_s, 0) | fmask
                            if hi == 1:
                                ns = base_s - val_sub
                                nxt_dp[ns] = nxt_get(ns, 0) | (fmask << 1)
            elif not need_cap:
                for state, fmask in cur_dp.items():
                    lo = lo_init
                    hi = hi_init
                    for sh, cap_after in existing:
                        rem = (state >> sh) & 15
                        if rem < hi:
                            hi = rem
                        nv = rem - cap_after
                        if nv > lo:
                            lo = nv
                    if lo <= hi:
                        base_s = state + base_add
                        for val in range(lo, hi + 1):
                            ns = base_s - val * val_sub
                            nxt_dp[ns] = nxt_get(ns, 0) | (fmask << val)
            else:
                for state, fmask in cur_dp.items():
                    lo = lo_init
                    hi = hi_init
                    for sh, cap_after in existing:
                        rem = (state >> sh) & 15
                        if rem < hi:
                            hi = rem
                        nv = rem - cap_after
                        if nv > lo:
                            lo = nv
                    if lo <= hi:
                        base_s = state + base_add
                        for val in range(lo, hi + 1):
                            shifted = (fmask << val) & m_cap_mask
                            if shifted:
                                ns = base_s - val * val_sub
                                nxt_dp[ns] = nxt_get(ns, 0) | shifted

            cur_dp = nxt_dp
            fwd[step + 1] = cur_dp

        comp_mine_masks.append(cur_dp.get(0, 0))
        comp_dp_data.append((k, order_ws, layers, fwd))

    # Stage 5: Global M combination across components + unconstrained outside cells
    num_comp = len(comp_mine_masks)
    if num_comp == 1:
        all_comp_bm = comp_mine_masks[0]
        others = [1]
    else:
        pref = [1] * (num_comp + 1)
        for i in range(num_comp):
            bm = comp_mine_masks[i]
            p = pref[i]
            nxt = 0
            while bm:
                lsb = bm & -bm
                nxt |= (p << (lsb.bit_length() - 1)) & m_cap_mask
                bm ^= lsb
            pref[i + 1] = nxt

        suff = [1] * (num_comp + 1)
        for i in range(num_comp - 1, -1, -1):
            bm = comp_mine_masks[i]
            s_bm = suff[i + 1]
            nxt = 0
            while bm:
                lsb = bm & -bm
                nxt |= (s_bm << (lsb.bit_length() - 1)) & m_cap_mask
                bm ^= lsb
            suff[i] = nxt

        all_comp_bm = pref[num_comp]
        others = [0] * num_comp
        for i in range(num_comp):
            p = pref[i]
            s_bm = suff[i + 1]
            oth = 0
            while p:
                lsb = p & -p
                oth |= (s_bm << (lsb.bit_length() - 1)) & m_cap_mask
                p ^= lsb
            others[i] = oth

    # Resolve outside cells
    if outside_count > 0:
        out_can_mine = False
        out_can_safe = False
        hi_u = outside_count if outside_count < m_rem else m_rem
        for u in range(hi_u + 1):
            if (all_comp_bm >> (m_rem - u)) & 1:
                if u > 0:
                    out_can_mine = True
                if u < outside_count:
                    out_can_safe = True
                if out_can_mine and out_can_safe:
                    break
        if out_can_mine and not out_can_safe:
            sure_mines += outside_count
        elif out_can_safe and not out_can_mine:
            sure_safe += outside_count

    # Stage 6: Backward DP pass per component with exact globally allowed mine counts
    for idx in range(num_comp):
        other = others[idx]
        if outside_count == 0:
            # allowed mk iff (other >> (m_rem - mk)) & 1
            allowed = 0
            bm = comp_mine_masks[idx]
            while bm:
                lsb = bm & -bm
                mk = lsb.bit_length() - 1
                bm ^= lsb
                rem_other = m_rem - mk
                if rem_other >= 0 and ((other >> rem_other) & 1):
                    allowed |= lsb
        else:
            allowed = 0
            bm = comp_mine_masks[idx]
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

        dp_entry = comp_dp_data[idx]
        if dp_entry[0] == 0:
            # O(1) closed-form resolution for 2-constraint, 3-twin-variable component
            _, t0, t1, w0, w1, w2 = dp_entry
            if allowed:
                min_mk = (allowed & -allowed).bit_length() - 1
                max_mk = allowed.bit_length() - 1
                tot_t = t0 + t1
                min_x1 = tot_t - max_mk
                max_x1 = tot_t - min_mk
                # v1
                if min_x1 == w1:
                    sure_mines += w1
                elif max_x1 == 0:
                    sure_safe += w1
                # v0: x0 = t0 - x1
                if t0 - max_x1 == w0:
                    sure_mines += w0
                elif t0 - min_x1 == 0:
                    sure_safe += w0
                # v2: x2 = t1 - x1
                if t1 - max_x1 == w2:
                    sure_mines += w2
                elif t1 - min_x1 == 0:
                    sure_safe += w2
            continue

        k, order_ws, layers, fwd = dp_entry
        need_next = {0: allowed}
        for step in range(k - 1, -1, -1):
            lo_init, hi_init, base_add, val_sub, existing = layers[step]
            w_i = order_ws[step]
            can_mine = False
            can_safe = False
            need_cur = {}
            need_get = need_next.get
            cur_dp = fwd[step]
            nex = len(existing)

            if w_i == 1:
                if nex == 0:
                    if lo_init <= hi_init:
                        for state, fmask in cur_dp.items():
                            base_s = state + base_add
                            acc = 0
                            if lo_init == 0:
                                nm = need_get(base_s)
                                if nm:
                                    vp = fmask & nm
                                    if vp:
                                        acc |= vp
                                        can_safe = True
                            if hi_init == 1:
                                nm = need_get(base_s - val_sub)
                                if nm:
                                    vp = fmask & (nm >> 1)
                                    if vp:
                                        acc |= vp
                                        can_mine = True
                            if acc and step > 0:
                                need_cur[state] = acc
                elif nex == 1:
                    sh0, cap0 = existing[0]
                    for state, fmask in cur_dp.items():
                        rem0 = (state >> sh0) & 15
                        lo = lo_init
                        hi = hi_init
                        if rem0 < hi:
                            hi = rem0
                        nv = rem0 - cap0
                        if nv > lo:
                            lo = nv
                        if lo <= hi:
                            base_s = state + base_add
                            acc = 0
                            if lo == 0:
                                nm = need_get(base_s)
                                if nm:
                                    vp = fmask & nm
                                    if vp:
                                        acc |= vp
                                        can_safe = True
                            if hi == 1:
                                nm = need_get(base_s - val_sub)
                                if nm:
                                    vp = fmask & (nm >> 1)
                                    if vp:
                                        acc |= vp
                                        can_mine = True
                            if acc and step > 0:
                                need_cur[state] = acc
                elif nex == 2:
                    (sh0, cap0), (sh1, cap1) = existing
                    for state, fmask in cur_dp.items():
                        lo = lo_init
                        hi = hi_init
                        rem0 = (state >> sh0) & 15
                        if rem0 < hi:
                            hi = rem0
                        nv = rem0 - cap0
                        if nv > lo:
                            lo = nv
                        rem1 = (state >> sh1) & 15
                        if rem1 < hi:
                            hi = rem1
                        nv = rem1 - cap1
                        if nv > lo:
                            lo = nv
                        if lo <= hi:
                            base_s = state + base_add
                            acc = 0
                            if lo == 0:
                                nm = need_get(base_s)
                                if nm:
                                    vp = fmask & nm
                                    if vp:
                                        acc |= vp
                                        can_safe = True
                            if hi == 1:
                                nm = need_get(base_s - val_sub)
                                if nm:
                                    vp = fmask & (nm >> 1)
                                    if vp:
                                        acc |= vp
                                        can_mine = True
                            if acc and step > 0:
                                need_cur[state] = acc
                else:
                    for state, fmask in cur_dp.items():
                        lo = lo_init
                        hi = hi_init
                        for sh, cap_after in existing:
                            rem = (state >> sh) & 15
                            if rem < hi:
                                hi = rem
                            nv = rem - cap_after
                            if nv > lo:
                                lo = nv
                        if lo <= hi:
                            base_s = state + base_add
                            acc = 0
                            if lo == 0:
                                nm = need_get(base_s)
                                if nm:
                                    vp = fmask & nm
                                    if vp:
                                        acc |= vp
                                        can_safe = True
                            if hi == 1:
                                nm = need_get(base_s - val_sub)
                                if nm:
                                    vp = fmask & (nm >> 1)
                                    if vp:
                                        acc |= vp
                                        can_mine = True
                            if acc and step > 0:
                                need_cur[state] = acc
            else:
                for state, fmask in cur_dp.items():
                    lo = lo_init
                    hi = hi_init
                    for sh, cap_after in existing:
                        rem = (state >> sh) & 15
                        if rem < hi:
                            hi = rem
                        nv = rem - cap_after
                        if nv > lo:
                            lo = nv
                    if lo <= hi:
                        base_s = state + base_add
                        acc = 0
                        for val in range(lo, hi + 1):
                            nm = need_get(base_s - val * val_sub)
                            if nm:
                                vp = fmask & (nm >> val)
                                if vp:
                                    acc |= vp
                                    if val > 0:
                                        can_mine = True
                                    if val < w_i:
                                        can_safe = True
                        if acc and step > 0:
                            need_cur[state] = acc

            if can_mine and not can_safe:
                sure_mines += w_i
            elif can_safe and not can_mine:
                sure_safe += w_i
            need_next = need_cur

    return sure_mines, sure_safe


def solve_text(text):
    tokens = text.split()
    if not tokens:
        return ""
    t = int(tokens[0])
    pos = 1
    out = []
    for _ in range(t):
        r = int(tokens[pos])
        c = int(tokens[pos + 1])
        m = int(tokens[pos + 2])
        pos += 3
        grid = tokens[pos:pos + r]
        pos += r
        sm, ss = solve_board(r, c, m, grid)
        out.append(f"{sm} {ss}")
    return "\n".join(out) + "\n"


def main():
    in_dir = os.environ.get("MAKEFUN_INPUT_DIR", "/input")
    out_dir = os.environ.get("MAKEFUN_OUTPUT_DIR", "/output")
    if os.path.isdir(in_dir):
        entries = sorted(os.listdir(in_dir))
        in_file = None
        for name in entries:
            if name.endswith(".in"):
                in_file = name
                break
        if in_file is None and entries:
            in_file = entries[0]
        if in_file is None:
            return
        stem = in_file[:-3] if in_file.endswith(".in") else in_file
        with open(os.path.join(in_dir, in_file), "r", encoding="utf-8") as f:
            text = f.read()
        result = solve_text(text)
        os.makedirs(out_dir, exist_ok=True)
        with open(os.path.join(out_dir, stem + ".out"), "w", encoding="utf-8") as f:
            f.write(result)
    else:
        text = sys.stdin.read()
        result = solve_text(text)
        sys.stdout.write(result)


if __name__ == "__main__":
    main()
