#!/usr/bin/env python3
"""
Standalone exact integer/rational verifier for Pod 144 results on Alpern's
Symmetric Rendezvous on a Line (OMA.S_opg_rendezvous_on_a_line.main).

Verifies with ZERO floating-point trust in any mathematical inequality:

  [STAGE A] Exact Directed-Line Lower Bound R_U >= 9065043639 / 2147483648 = 4.221239890438...
    - Uses exact int32 word-negation-symmetric SOS factors Up, Um in Z^{176 x 2048} (n=12, D=2^16)
      with hierarchical subtree weights dw = {(10, 5/20), (11, 8/20), (12, 7/20)} and seed
      r0 = 4318 / 1024 = 4.216796875.
    - Verifies Cauchy-Schwarz bit-exactness (< 2^52) of float64 DGEMM, zero fractional parts
      across all 2 * 2048^2 entries, and pure-Python arbitrary-precision int cross-checks on
      both block argmins and 100 random pairs.
    - Applies the exact 5-line bootstrap theorem proving R_U >= 9065043639 / 2147483648 > 4322 / 1024.

  [STAGE B] Exact Undirected-Line Lower Bound R_s via Adaptive Variable-Depth Prefix Tree T
            (ptree_D19_N10632.npy, N=10,632 leaves, depths 7..19), Exact Unequal-Depth Joint
            2-Lipschitz Continuation, Zero-Leakage Hierarchical Subtree R_U Injection, and
            Overlapping 2-Layer Full-Rank Block-Diagonal + Low-Rank SOS Certificate:
              S = (1 / D_q^2) * (U^T U + block_diag_0(L_A^T L_A) + block_diag_{bsz/2}(L_B^T L_B)) >= 0.
    - Verifies prefix-freeness and exact Kraft completeness sum_{u in L(T)} 2^(-(d_u - 1)) = 1
      in pure Python int arithmetic via exact dyadic interval partitioning.
    - Verifies exact zero-leakage subtree weights sum_{z <= u} theta_z = 1 for every leaf u.
    - Verifies Cauchy-Schwarz bit-exactness (< 2^52) and zero-fractional-part exactness of
      U^T U, L_A^T L_A, and L_B^T L_B, plus explicit int64 non-overflow guards.
    - Cross-checks global argmin (i*, j*) and 200 deterministic pairs (50 diagonal, 50 L_A-block,
      50 L_B-block, 50 global random) via an independent pure-Python arbitrary-precision int
      implementation of the unequal-depth joint 2-Lipschitz formula and all three SOS Gram sums.
"""

import os
import time
from fractions import Fraction
from pathlib import Path
import numpy as np

os.environ.setdefault("OMP_NUM_THREADS", "3")
os.environ.setdefault("OPENBLAS_NUM_THREADS", "3")

HERE = Path(__file__).resolve().parent

HDVZ_LOWER   = Fraction(41520, 10000)
HDVZ_UPPER   = Fraction(6073201717256563, 1427981319870299)
POD137_LOWER = Fraction(36346821913, 8589934592)
POD137_UPPER = Fraction(42510684588825889, 9998085841071226)
POD144_D17   = Fraction(18239129545, 4294967296)
CONJECTURE   = Fraction(17, 4)


def make_uniform_blocks(N: int, bsz: int, offset: int = 0):
    blocks = []
    if offset > 0:
        blocks.append((0, min(offset, N)))
    i = offset
    while i < N:
        blocks.append((i, min(i + bsz, N)))
        i += bsz
    return blocks


def verify_stage_A_RU() -> Fraction:
    t0 = time.time()
    n = 12
    N = 1 << (n - 1)  # 2048
    D_u = 1 << 16     # 65536
    D2 = D_u * D_u
    r0_num, r0_den = 4318, 1024  # 4.216796875
    dw_num = [(10, 5), (11, 8), (12, 7)]
    dw_den = 20
    assert sum(w for _, w in dw_num) == dw_den
    Q_B = 2 * dw_den * r0_den  # 40960

    ru_npz = np.load(HERE / "cert_RU_n12_int32.npz")
    Up = ru_npz["cert_RU_n12_Up_int32"]
    Um = ru_npz["cert_RU_n12_Um_int32"]
    assert Up.dtype == np.int32 and Um.dtype == np.int32
    assert Up.shape[1] == N and Um.shape[1] == N
    rank_p, rank_m = Up.shape[0], Um.shape[0]

    max_cp = int(np.sum(Up.astype(np.int64) ** 2, axis=0).max())
    max_cm = int(np.sum(Um.astype(np.int64) ** 2, axis=0).max())
    assert max_cp < (1 << 52) and max_cm < (1 << 52), f"DGEMM exactness failed: {max_cp}, {max_cm}"

    words = np.arange(N, dtype=np.uint64) | (np.uint64(1) << (n - 1))
    pos = np.zeros((N, n + 1), dtype=np.int16)
    cur = np.zeros(N, dtype=np.int16)
    for t in range(n):
        bit = ((words >> (n - 1 - t)) & 1).astype(np.int16)
        cur = cur + (2 * bit - 1)
        pos[:, t + 1] = cur

    Up_f64 = Up.astype(np.float64)
    Um_f64 = Um.astype(np.float64)
    idx_all = np.arange(N, dtype=np.int32)
    min_11 = None; arg_11 = (-1, -1)
    min_12 = None; arg_12 = (-1, -1)
    chunk = 512

    for i0 in range(0, N, chunk):
        i1 = min(N, i0 + chunk)
        pi = pos[i0:i1]
        C = i1 - i0

        def ev(a, b):
            alive = np.ones((C, N), dtype=bool)
            hsum = np.ones((C, N), dtype=np.int16)
            for t in range(1, n):
                diff = a * pi[:, t : t + 1] - b * pos[None, :, t]
                alive &= diff < 2
                hsum += alive
            diff_n = a * pi[:, n : n + 1] - b * pos[None, :, n]
            alive_n = alive & (diff_n < 2)
            dh = np.where(alive_n, (2 - diff_n) >> 1, 0)
            return (hsum + dh).astype(np.int64)

        B11_2 = ev(1, 1) + ev(-1, -1)
        B12_2 = 1 + ev(-1, 1)

        r_idx = idx_all[i0:i1, None]
        c_idx = idx_all[None, :]
        c_theta = np.zeros((C, N), dtype=np.int64)
        val_num = np.zeros((C, N), dtype=np.int64)
        for d, wn in dw_num:
            shift = n - d
            same = ((r_idx >> shift) == (c_idx >> shift)).astype(np.int64)
            c_theta += wn * same
            val_num += wn * (2 * (d * r0_den + r0_num)) * same
        QB_B11 = (dw_den - c_theta) * B11_2 * r0_den + val_num
        QB_B12 = dw_den * B12_2 * r0_den

        Gp_f = Up_f64[:, i0:i1].T @ Up_f64
        Gm_f = Um_f64[:, i0:i1].T @ Um_f64
        Gp = np.rint(Gp_f).astype(np.int64)
        Gm = np.rint(Gm_f).astype(np.int64)
        assert np.array_equal(Gp_f, Gp.astype(np.float64))
        assert np.array_equal(Gm_f, Gm.astype(np.float64))

        S11 = QB_B11 * D2 - Q_B * (Gp + Gm)
        S12 = QB_B12 * D2 - Q_B * (Gp - Gm)

        idx1 = int(np.argmin(S11)); r1, c1 = divmod(idx1, N); v1 = int(S11[r1, c1])
        idx2 = int(np.argmin(S12)); r2, c2 = divmod(idx2, N); v2 = int(S12[r2, c2])
        if min_11 is None or v1 < min_11: min_11 = v1; arg_11 = (i0 + r1, c1)
        if min_12 is None or v2 < min_12: min_12 = v2; arg_12 = (i0 + r2, c2)

    def py_check_dir(i: int, j: int, block_type: int) -> int:
        pi_l = [int(x) for x in pos[i]]
        pj_l = [int(x) for x in pos[j]]
        def hit_or_rem(a, b):
            for t in range(1, n + 1):
                if a * pi_l[t] - b * pj_l[t] >= 2:
                    return t
            d = 2 - (a * pi_l[n] - b * pj_l[n])
            assert d >= 2 and d % 2 == 0
            return n + (d // 2)
        gp = sum(int(Up[k, i]) * int(Up[k, j]) for k in range(rank_p))
        gm = sum(int(Um[k, i]) * int(Um[k, j]) for k in range(rank_m))
        if block_type == 11:
            b2 = hit_or_rem(1, 1) + hit_or_rem(-1, -1)
            c_th = 0; v_num = 0
            for d, wn in dw_num:
                if (i >> (n - d)) == (j >> (n - d)):
                    c_th += wn
                    v_num += wn * 2 * (d * r0_den + r0_num)
            qb = (dw_den - c_th) * b2 * r0_den + v_num
            return qb * D2 - Q_B * (gp + gm)
        else:
            b2 = 1 + hit_or_rem(-1, 1)
            qb = dw_den * b2 * r0_den
            return qb * D2 - Q_B * (gp - gm)

    assert py_check_dir(arg_11[0], arg_11[1], 11) == min_11
    assert py_check_dir(arg_12[0], arg_12[1], 12) == min_12
    rng = np.random.default_rng(144)
    for _ in range(100):
        ri = int(rng.integers(0, N)); rj = int(rng.integers(0, N))
        assert py_check_dir(ri, rj, 11) >= min_11
        assert py_check_dir(ri, rj, 12) >= min_12

    m_int = min(min_11, min_12)
    lam0 = Fraction(m_int, Q_B * D2)
    r0 = Fraction(r0_num, r0_den)
    assert lam0 > r0, f"Bootstrap failed: {float(lam0)} <= {float(r0)}"

    print("=== [STAGE A] EXACT DIRECTED-LINE SOS LOWER BOUND (R_U) VERIFIED ===")
    print(f"  Horizon/size    : n={n}, N_half={N} (full 2^12=4096 via sigma-symmetry), rank=({rank_p},{rank_m}), D={D_u}")
    print(f"  Exactness check : max_col_norm_sq = ({max_cp}, {max_cm}) < 2^52 -> 100% bit-exact")
    print(f"  Pure-Python chk : argmin B11={arg_11}, B12={arg_12} + 100 random pairs -> PASS")
    print(f"  Bootstrap       : r0 = {r0} = {float(r0):.10f} < lambda0 = {float(lam0):.12f}")
    print(f"  EXACT R_U >=    : {lam0.numerator} / {lam0.denominator} = {float(lam0):.15f} ({time.time()-t0:.2f}s)")
    return lam0


def verify_tree_complete_and_prefix_free(leaves):
    """Exact pure-Python check that leaves form a complete prefix-free binary tree starting with +1."""
    assert len(leaves) > 0
    seen = set()
    max_d = max(d for _, d in leaves)
    intervals = []
    for code, d in leaves:
        assert d >= 1, f"Invalid depth {d}"
        assert (code >> (d - 1)) == 1 and code < (1 << d), f"Leaf ({code},{d}) invalid MSB"
        assert (code, d) not in seen, f"Duplicate leaf ({code},{d})"
        seen.add((code, d))
        lo = (code - (1 << (d - 1))) << (max_d - d)
        hi = lo + (1 << (max_d - d))
        intervals.append((lo, hi))
    intervals.sort()
    cur = 0
    for lo, hi in intervals:
        assert lo == cur, f"Tree gap or overlap at {cur} vs [{lo}, {hi})!"
        cur = hi
    assert cur == (1 << (max_d - 1)), f"Incomplete tree: covered {cur} != {1<<(max_d-1)}"
    return max_d


def verify_stage_B_overlapping(
    R_U_proved: Fraction,
    tree_file: str,
    U_file: str,
    LA_file: str,
    LB_file: str,
    bsz: int,
    dw_num: dict,
    dw_den: int,
    rU_num: int,
    rU_den: int,
    D_q: int = 1 << 17,
) -> Fraction:
    t0 = time.time()
    rU_used = Fraction(rU_num, rU_den)
    assert R_U_proved >= rU_used, f"Injected R_U {rU_used} exceeds proved {R_U_proved}!"
    assert sum(dw_num.values()) <= dw_den and all(v >= 0 for v in dw_num.values())

    blk_npz = np.load(HERE / LA_file)
    arr = blk_npz[tree_file]
    leaves = [(int(c), int(d)) for c, d in arr]
    N = len(leaves)
    D_max = verify_tree_complete_and_prefix_free(leaves)
    min_d = min(d for _, d in leaves)

    U_int = np.load(HERE / U_file)["cert_D19_ov_U_int32"]
    LA_int = blk_npz["cert_D19_ov_LA_int32"]
    LB_int = blk_npz["cert_D19_ov_LB_int32"]
    assert U_int.dtype == np.int32 and LA_int.dtype == np.int32 and LB_int.dtype == np.int32
    assert U_int.shape[1] == N
    rank = U_int.shape[0]

    max_cns_U = int(np.sum(U_int.astype(np.int64) ** 2, axis=0).max())
    max_cns_LA = int(np.sum(LA_int.astype(np.int64) ** 2, axis=1).max())
    max_cns_LB = int(np.sum(LB_int.astype(np.int64) ** 2, axis=1).max())
    assert max_cns_U < (1 << 52) and max_cns_LA < (1 << 52) and max_cns_LB < (1 << 52)

    Q_B = 4 * dw_den * rU_den
    D2 = D_q * D_q
    # Explicit int64 non-overflow guard for Q_B * G_int:
    # |G_int[i, j]| <= max_cns_U + max_cns_LA + max_cns_LB by Cauchy-Schwarz.
    max_gram_bound = max_cns_U + max_cns_LA + max_cns_LB
    assert Q_B * max_gram_bound < (1 << 62), f"int64 overflow risk in Q_B * G_int: {Q_B * max_gram_bound}"

    pos = np.zeros((N, D_max + 1), dtype=np.int16)
    depths = np.array([d for _, d in leaves], dtype=np.int16)
    for i, (code, d) in enumerate(leaves):
        cur = 0
        for t in range(1, d + 1):
            cur += 1 if ((code >> (d - t)) & 1) else -1
            pos[i, t] = cur
        if d < D_max:
            pos[i, d + 1 :] = cur
    t_grid = np.arange(D_max + 1, dtype=np.int16)[None, :]
    slack_arr = np.maximum(0, t_grid - depths[:, None])

    active_depths = sorted([d for d, w in dw_num.items() if w > 0])
    pref_code = np.full((len(active_depths), N), -1, dtype=np.int64)
    for k, d in enumerate(active_depths):
        for i, (code, di) in enumerate(leaves):
            if di > d:
                pref_code[k, i] = code >> (di - d)
    leaf_w_num = np.array(
        [dw_den - sum(w for d, w in dw_num.items() if d < di) for _, di in leaves],
        dtype=np.int64,
    )
    assert np.all(leaf_w_num >= 0), "Negative leaf remainder weight!"

    # Build exact PSD block matrices P_A = L_A^T L_A and P_B = L_B^T L_B (bit-exact DGEMM verified entrywise!)
    layer_specs = [
        ("L_A", LA_int, make_uniform_blocks(N, bsz, 0)),
        ("L_B", LB_int, make_uniform_blocks(N, bsz, bsz // 2)),
    ]
    P_layers = []
    leaf_to_blk_layers = []
    for name, L_int, blocks in layer_specs:
        assert len(blocks) == L_int.shape[0], f"{name} block count mismatch: {len(blocks)} != {L_int.shape[0]}"
        P_list = []
        l2b = [(-1, -1)] * N
        for k, (Li, Ri) in enumerate(blocks):
            sz = Ri - Li
            assert sz <= L_int.shape[1]
            Lk_f64 = L_int[k, :sz, :sz].astype(np.float64)
            Pk_f64 = Lk_f64.T @ Lk_f64
            Pk_int = np.rint(Pk_f64).astype(np.int64)
            assert np.array_equal(Pk_f64, Pk_int.astype(np.float64)), f"Non-exact {name} block {k}!"
            P_list.append((Li, Ri, Pk_int))
            for a in range(sz):
                l2b[Li + a] = (k, a)
        P_layers.append(P_list)
        leaf_to_blk_layers.append((L_int, blocks, l2b))

    U_f64 = U_int.astype(np.float64)
    min_val = None
    argmin_ij = (-1, -1)
    max_QB_B = 0
    chunk = 512

    for i0 in range(0, N, chunk):
        i1 = min(N, i0 + chunk)
        C = i1 - i0
        pi = pos[i0:i1]; si = slack_arr[i0:i1]
        di = depths[i0:i1, None]; dj = depths[None, :]
        m_ij = np.minimum(di, dj); M_ij = np.maximum(di, dj)
        du_gt_dv = di > dj; dv_gt_du = dj > di

        alive_pp = np.ones((C, N), dtype=bool)
        alive_mm = np.ones((C, N), dtype=bool)
        alive_mp = np.ones((C, N), dtype=bool)
        hit_pp = np.zeros((C, N), dtype=np.int16)
        hit_mm = np.zeros((C, N), dtype=np.int16)
        hit_mp = np.zeros((C, N), dtype=np.int16)
        best_b4 = np.zeros((C, N), dtype=np.int16)
        best_tmp = np.zeros((C, N), dtype=np.int16)

        for t in range(1, D_max + 1):
            in_M = t <= M_ij
            if not in_M.any():
                break
            sl = si[:, t : t + 1] + slack_arr[None, :, t]
            pi_t = pi[:, t : t + 1]; pj_t = pos[None, :, t]
            U_pp = pi_t - pj_t + sl
            U_mm = -pi_t + pj_t + sl
            U_mp = -pi_t - pj_t + sl

            nh = alive_pp & in_M & (U_pp >= 2)
            hit_pp[nh] = t; alive_pp &= ~nh
            nh = alive_mm & in_M & (U_mm >= 2)
            hit_mm[nh] = t; alive_mm &= ~nh
            nh = alive_mp & in_M & (U_mp >= 2)
            hit_mp[nh] = t; alive_mp &= ~nh

            active = (t >= m_ij) & in_M
            if active.any():
                dh_pp = np.where(alive_pp, (2 - U_pp) >> 1, 0)
                dh_mm = np.where(alive_mm, (2 - U_mm) >> 1, 0)
                dh_mp = np.where(alive_mp, (2 - U_mp) >> 1, 0)
                t_pp = np.where(alive_pp, t + dh_pp, hit_pp)
                t_mm = np.where(alive_mm, t + dh_mm, hit_mm)
                t_mp = np.where(alive_mp, t + dh_mp, hit_mp)
                best_tmp = np.where(active, np.maximum(best_tmp, t_mp), best_tmp)

                both_pm = alive_pp & alive_mm
                km = t - m_ij
                bonus = np.zeros((C, N), dtype=np.int16)
                bonus = np.where(both_pm & (~alive_mp), 2, bonus)
                bonus = np.where(
                    alive_pp & (~alive_mm) & alive_mp,
                    np.minimum(dh_pp, dh_mp) + np.where(dv_gt_du, km, 0),
                    bonus,
                )
                bonus = np.where(
                    (~alive_pp) & alive_mm & alive_mp,
                    np.minimum(dh_mm, dh_mp) + np.where(du_gt_dv, km, 0),
                    bonus,
                )
                bonus = np.where(both_pm & alive_mp, np.where(dh_mp == 1, 4, 5), bonus)
                best_b4 = np.where(active, np.maximum(best_b4, 1 + t_pp + t_mm + t_mp + bonus), best_b4)

        c_theta = np.zeros((C, N), dtype=np.int64)
        val_sum = np.zeros((C, N), dtype=np.int64)
        for k, d in enumerate(active_depths):
            wn = dw_num[d]
            r_c = pref_code[k, i0:i1, None]
            c_c = pref_code[k, None, :]
            same = (r_c == c_c) & (r_c >= 0)
            if same.any():
                si64 = same.astype(np.int64)
                c_theta += wn * si64
                val_sum += wn * (d * rU_den + rU_num) * si64
        ar = np.arange(C)
        cols = ar + i0
        c_theta[ar, cols] += leaf_w_num[i0:i1]
        val_sum[ar, cols] += leaf_w_num[i0:i1] * (depths[i0:i1].astype(np.int64) * rU_den + rU_num)

        QB_B = (
            (dw_den - c_theta) * best_b4.astype(np.int64) * rU_den
            + c_theta * (1 + best_tmp.astype(np.int64)) * rU_den
            + 2 * val_sum
        )
        cm = int(QB_B.max())
        if cm > max_QB_B:
            max_QB_B = cm
        assert cm * D2 < (1 << 62), f"int64 overflow risk in QB_B * D2: {cm * D2}"

        G_f = U_f64[:, i0:i1].T @ U_f64
        G_int = np.rint(G_f).astype(np.int64)
        assert np.array_equal(G_f, G_int.astype(np.float64)), "Non-exact Gram entry!"
        for P_list in P_layers:
            for Li, Ri, Pk in P_list:
                if Ri <= i0 or Li >= i1:
                    continue
                r_start = max(Li, i0); r_end = min(Ri, i1)
                G_int[r_start - i0 : r_end - i0, Li : Ri] += Pk[r_start - Li : r_end - Li, :]

        slack = QB_B * D2 - Q_B * G_int
        idx = int(np.argmin(slack))
        lr, lc = divmod(idx, N)
        lv = int(slack[lr, lc])
        if min_val is None or lv < min_val:
            min_val = lv
            argmin_ij = (i0 + lr, lc)

    # Independent pure-Python arbitrary-precision int cross-check!
    def py_check_pair(i: int, j: int) -> int:
        ci, di = leaves[i]; cj, dj = leaves[j]
        pu = [0]
        for t in range(1, di + 1):
            pu.append(pu[-1] + (1 if ((ci >> (di - t)) & 1) else -1))
        pv = [0]
        for t in range(1, dj + 1):
            pv.append(pv[-1] + (1 if ((cj >> (dj - t)) & 1) else -1))
        m = min(di, dj); M = max(di, dj)
        orients = [(1, 1), (-1, -1), (-1, 1)]
        alive = [True, True, True]
        hit = [0, 0, 0]
        for t in range(1, m + 1):
            for o, (a, b) in enumerate(orients):
                if alive[o] and (a * pu[t] - b * pv[t] >= 2):
                    alive[o] = False; hit[o] = t
        b4_best = 0; tmp_best = 0
        for k in range(m, M + 1):
            dh = [0, 0, 0]
            for o, (a, b) in enumerate(orients):
                if alive[o]:
                    if k == m: U_v = a * pu[m] - b * pv[m]
                    elif di > dj: U_v = a * pu[k] - b * pv[m] + (k - m)
                    else: U_v = a * pu[m] - b * pv[k] + (k - m)
                    if k > m and U_v >= 2:
                        alive[o] = False; hit[o] = k
                    else:
                        assert (2 - U_v) >= 2 and (2 - U_v) % 2 == 0
                        dh[o] = (2 - U_v) // 2
            t_pp = (k + dh[0]) if alive[0] else hit[0]
            t_mm = (k + dh[1]) if alive[1] else hit[1]
            t_mp = (k + dh[2]) if alive[2] else hit[2]
            if t_mp > tmp_best: tmp_best = t_mp
            bon = 0
            if alive[0] and alive[1] and (not alive[2]): bon = 2
            elif alive[0] and (not alive[1]) and alive[2]: bon = min(dh[0], dh[2]) + ((k - m) if dj > di else 0)
            elif (not alive[0]) and alive[1] and alive[2]: bon = min(dh[1], dh[2]) + ((k - m) if di > dj else 0)
            elif alive[0] and alive[1] and alive[2]: bon = 4 if dh[2] == 1 else 5
            val = 1 + t_pp + t_mm + t_mp + bon
            if val > b4_best: b4_best = val

        c_th = 0; v_sum = 0
        for d in active_depths:
            if di > d and dj > d and (ci >> (di - d)) == (cj >> (dj - d)):
                wn = dw_num[d]
                c_th += wn; v_sum += wn * (d * rU_den + rU_num)
        if i == j:
            lw = dw_den - sum(w for d, w in dw_num.items() if d < di)
            c_th += lw; v_sum += lw * (di * rU_den + rU_num)
        assert 0 <= c_th <= dw_den
        qb = (dw_den - c_th) * b4_best * rU_den + c_th * (1 + tmp_best) * rU_den + 2 * v_sum

        gram = sum(int(U_int[r, i]) * int(U_int[r, j]) for r in range(rank))
        for L_int, blocks, l2b in leaf_to_blk_layers:
            bi, oi = l2b[i]; bj, oj = l2b[j]
            if bi == bj:
                sz = blocks[bi][1] - blocks[bi][0]
                gram += sum(int(L_int[bi, r, oi]) * int(L_int[bi, r, oj]) for r in range(sz))
        return qb * D2 - Q_B * gram

    assert py_check_pair(argmin_ij[0], argmin_ij[1]) == min_val, "Pure-Python argmin mismatch!"
    rng = np.random.default_rng(14409)
    # Test 200 pairs: 50 diagonal, 50 within-LA-block, 50 within-LB-block, 50 global random!
    for k in range(200):
        if k < 50:
            ri = int(rng.integers(0, N)); rj = ri
        elif k < 100:
            blks = layer_specs[0][2]
            Li, Ri = blks[int(rng.integers(0, len(blks)))]
            ri = int(rng.integers(Li, Ri)); rj = int(rng.integers(Li, Ri))
        elif k < 150:
            blks = layer_specs[1][2]
            Li, Ri = blks[int(rng.integers(0, len(blks)))]
            ri = int(rng.integers(Li, Ri)); rj = int(rng.integers(Li, Ri))
        else:
            ri = int(rng.integers(0, N)); rj = int(rng.integers(0, N))
        assert py_check_pair(ri, rj) >= min_val, f"Pure-Python pair ({ri},{rj}) below min_val!"

    R_lower = Fraction(min_val, Q_B * D2)
    assert R_lower > POD144_D17, "Did not beat Pod 144 D=17 checkpoint!"

    print("\n=== [STAGE B] EXACT UNDIRECTED-LINE SOS LOWER BOUND (R_s) VERIFIED ===")
    print(f"  Adaptive tree   : {tree_file} (N={N} leaves, depths {min_d}..{D_max}, exact Kraft=1, prefix-free: PASS)")
    print(f"  Certificate     : {U_file} (rank={rank}) + 2x overlapping {bsz}x{bsz} ({LA_file} K={LA_int.shape[0]}, {LB_file} K={LB_int.shape[0]}), D_q={D_q}")
    print(f"  Injected R_U    : {rU_num}/{rU_den} = {float(rU_used):.10f} <= proved {float(R_U_proved):.10f} (PASS)")
    print(f"  Exactness check : max_cns = ({max_cns_U}, {max_cns_LA}, {max_cns_LB}) << 2^52; max(QB_B*D^2)={max_QB_B*D2:.3e} < 2^62 -> 100% bit-exact")
    print(f"  Pure-Python chk : argmin {argmin_ij} + 200 pairs (diag/LA/LB/global) -> PASS")
    print(f"  EXACT R_lower   : {R_lower.numerator} / {R_lower.denominator}")
    print(f"  Decimal R_lower : {float(R_lower):.15f}")
    print(f"  vs HDVZ (2008)  : {float(R_lower - HDVZ_LOWER):+.15f}")
    print(f"  vs Pod 137 (B15): {float(R_lower - POD137_LOWER):+.15f}")
    print(f"  vs Pod 144 (D17): {float(R_lower - POD144_D17):+.15f}")
    print(f"  Gap to 17/4     : {float(CONJECTURE - R_lower):+.15f}  (elapsed {time.time()-t0:.2f}s)")
    return R_lower


def main():
    R_U_proved = verify_stage_A_RU()
    R_lower = verify_stage_B_overlapping(
        R_U_proved=R_U_proved,
        tree_file="ptree_D19_N10632",
        U_file="cert_D19_U_int32.npz",
        LA_file="cert_D19_blocks_int32.npz",
        LB_file="cert_D19_blocks_int32.npz",
        bsz=256,
        dw_num={17: 3, 18: 4, 19: 3},
        dw_den=10,
        rU_num=4322,
        rU_den=1024,
        D_q=1 << 17,
    )
    old_width = float(POD137_UPPER - POD137_LOWER)
    new_width = float(POD137_UPPER - R_lower)
    hdvz_width = float(HDVZ_UPPER - HDVZ_LOWER)
    print("\n=== [SUMMARY] EXACT RATIONAL BRACKET FOR ALPERN'S RENDEZVOUS VALUE R ===")
    print(f"  Exact R_lower      : {R_lower.numerator} / {R_lower.denominator} = {float(R_lower):.15f}")
    print(f"  Exact R_upper(p137): {POD137_UPPER.numerator} / {POD137_UPPER.denominator} = {float(POD137_UPPER):.15f}")
    print(f"  NEW bracket width  : {new_width:.12f}  ({old_width/new_width:.2f}x narrower than Pod 137, {hdvz_width/new_width:.2f}x narrower than prior lit!)")
    if R_lower > CONJECTURE:
        print(f"  *** DIRECT REFUTATION PROVED: R >= {float(R_lower):.12f} > 17/4 = 4.25! ***")
    else:
        print(f"  Distance below 4.25: {float(CONJECTURE - R_lower):.12f}")
    print("ALL CHECKS PASSED (exit 0).")


if __name__ == "__main__":
    main()
