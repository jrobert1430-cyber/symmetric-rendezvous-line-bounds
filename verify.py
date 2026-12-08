#!/usr/bin/env python3
"""
Standalone exact rational verifier for dual world-record bounds on Alpern's
Symmetric Rendezvous Search Problem on the real line (initial separation 2,
maximum speed 1).

Verifies with ZERO floating-point approximation in the proof certificates:
  1. Exact rational UPPER BOUND via a 29-step negative-drift (end_pos = -1)
     distance-preserving renewal policy (policy_R29_int.tsv, 3,600 words):
       - Checks every word has length 29, starts with +1, and ends at -1.
       - Verifies explicitly that ZERO opposite-orientation pairs survive step 29
         (proving every surviving pair ends at signed separation +2 with aligned
         orientations, so independent fresh fair coins in the next block yield an
         exact renewal process in Alpern's continuous 1-Lipschitz model).
       - Computes exact integer survival masses S_0..S_29 and exact Fraction
         R_upper = (sum_{t=0}^{28} S_t) / (S_0 - S_29), comparing against
         Han-Du-Vera-Zuluaga (2008), Tanaka (Dec 2026), Rowland (Nov 2026),
         and Peter Master's Nov 28, 2026 record (6073201717256563/1427981319870299).

  2. Exact rational LOWER BOUND via a rank-192 exact integer Sum-of-Squares (SOS)
     certificate U in Z^{192 x 16384} (cert_U_B15_int32.npy, D = 2^17 = 131072)
     on the 15-step exact residual-distance lower-bound matrix B_15:
       - For every pair of infinite 1-Lipschitz grid paths with 15-step prefixes
         (w_i, w_j) and orientations (a, b) in {+1, -1}^2, if they survive step 15
         at separation d = 2 + b*y_15 - a*x_15 >= 2, max closing speed 2 implies
         T >= 15 + d/2, hence E_{a,b}[T] >= B_15(i, j) = B4(i, j) / 4.
       - Transfers to continuous 1-Lipschitz paths via Han-Du-Vera-Zuluaga (2008,
         Operations Research 56(3):772-782, Theorem 1).
       - For any probability law p on the 2^14 = 16,384 prefixes:
           p^T B_15 p = ||(U/D) p||_2^2 + p^T (B_15 - (U^T U)/D^2) p
                      >= min_{i,j} (D^2 * B4_{i,j} - 4 * (U^T U)_{i,j}) / (4 * D^2).
       - Asserts max_i ||U_i||_2^2 < 2^52 (guaranteeing by Cauchy-Schwarz that
         every partial sum in IEEE-754 float64 DGEMM of exact integers has
         magnitude < 2^52 < 2^53 and is therefore 100% bit-exact with zero ULP
         rounding), AND independently cross-checks a global minimizer pair
         (i*, j*) and 200 deterministic sample pairs in pure Python arbitrary-
         precision int arithmetic.
       - Compares against Han-Du-Vera-Zuluaga (Operations Research 2008: 4.1520)
         and Toru Tanaka (Palomar Registry Dec 2026: 4199/1000 = 4.199).
"""

import argparse
import hashlib
import json
import os
import sys
import time
from datetime import datetime, timezone
from fractions import Fraction
from pathlib import Path
import numpy as np

os.environ.setdefault("OMP_NUM_THREADS", "3")
os.environ.setdefault("OPENBLAS_NUM_THREADS", "3")

HERE = Path(__file__).resolve().parent

HDVZ_LOWER = Fraction(41520, 10000)
HDVZ_UPPER = Fraction(42574, 10000)
TANAKA_LOWER = Fraction(4199, 1000)
TANAKA_UPPER = Fraction(425452, 100000)
ROWLAND_UPPER = Fraction(8502716049883161287, 1999178267027596331)
PMASTER_FRAC = Fraction(6073201717256563, 1427981319870299)


def verify_upper_bound() -> tuple[Fraction, dict[str, object]]:
    t0 = time.time()
    M = 29
    policy_path = HERE / "policy_R29_int.tsv"
    words = []
    weights = []
    seen = set()
    with open(policy_path, "r") as f:
        for line in f:
            h, w_str = line.strip().split()
            val = int(h, 16)
            w = int(w_str)
            assert w > 0, f"Non-positive weight for {h}"
            assert val not in seen, f"Duplicate word {h}"
            seen.add(val)
            assert val < (1 << M) and (val >> (M - 1)) == 1, f"Word {h} invalid MSB for M={M}"
            bits = [(val >> (M - 1 - k)) & 1 for k in range(M)]
            words.append(bits)
            weights.append(w)

    N = len(words)
    W = np.array(weights, dtype=np.int64)
    W_sum = int(sum(weights))
    steps = np.array(words, dtype=np.int8) * 2 - 1  # (N, M)
    pos = np.zeros((N, M + 1), dtype=np.int8)
    pos[:, 1:] = np.cumsum(steps, axis=1)

    # Structural check: every word starts at +1 (t=1) and ends at -1 (t=M)
    assert np.all(pos[:, 1] == 1), "All words must start with +1"
    assert np.all(pos[:, M] == -1), "All words must end at -1 for negative-drift renewal"

    # Exact integer survival counts across all 4 orientation combinations:
    # (a, b) in {(1,1), (1,-1), (-1,1), (-1,-1)}
    # Using exact Python arbitrary-precision int accumulation!
    S = [0] * (M + 1)
    opp_surv_M = 0
    same_surv_M = 0
    chunk = 256

    for a, b in [(1, 1), (1, -1), (-1, 1), (-1, -1)]:
        p1_all = a * pos  # (N, M+1)
        p2_all = b * pos  # (N, M+1)
        for i0 in range(0, N, chunk):
            i1 = min(N, i0 + chunk)
            p1 = p1_all[i0:i1]  # (C, M+1)
            w1 = weights[i0:i1]
            alive = np.ones((i1 - i0, N), dtype=bool)
            for t in range(M + 1):
                if t > 0:
                    diff = p1[:, t : t + 1] - p2_all[None, :, t]
                    alive &= diff < 2
                # row_w[r] = sum_{j: alive[r,j]} W[j] <= W_sum (~1e8 << 2^63)
                row_w = alive.astype(np.int64) @ W
                acc_t = sum(w1[r] * int(row_w[r]) for r in range(i1 - i0))
                S[t] += acc_t
                if t == M:
                    if a == b:
                        same_surv_M += acc_t
                    else:
                        opp_surv_M += acc_t

    S0 = 4 * W_sum * W_sum
    assert S[0] == S0, f"S[0] mismatch: {S[0]} != {S0}"
    assert opp_surv_M == 0, f"Opposite-orientation survival must be 0, got {opp_surv_M}"
    assert same_surv_M == S[M], "All surviving pairs must have aligned orientations a == b"

    # Exact rational block expectation and renewal value
    num_a = sum(S[:M])
    a_M = Fraction(num_a, S0)
    p_M = Fraction(S[M], S0)
    R_upper = Fraction(num_a, S0 - S[M])
    assert R_upper == a_M / (1 - p_M)
    assert R_upper < PMASTER_FRAC, "Did not beat Peter Master's Nov 28, 2026 record!"
    assert R_upper < ROWLAND_UPPER, "Did not beat Rowland's Nov 2026 record!"
    assert R_upper < TANAKA_UPPER, "Did not beat Tanaka's Dec 2026 record!"
    assert R_upper < HDVZ_UPPER, "Did not beat HDVZ 2008 upper bound!"

    elapsed = time.time() - t0
    print("=== [1] EXACT RATIONAL UPPER BOUND VERIFIED ===")
    print(f"  Policy file     : {policy_path.name} (M={M}, end_pos=-1, N={N} words, sum_W={W_sum})")
    print(f"  Opp-sign surv   : {opp_surv_M} (EXACT 0 -> 100% distance-preserving renewal)")
    print(f"  a_29            : {a_M.numerator} / {a_M.denominator} ({float(a_M):.15f})")
    print(f"  p_29            : {p_M.numerator} / {p_M.denominator} ({float(p_M):.15f})")
    print(f"  EXACT R_upper   : {R_upper.numerator} / {R_upper.denominator}")
    print(f"  Decimal R_upper : {float(R_upper):.15f}")
    print(f"  Master (2026)   : {float(PMASTER_FRAC):.15f}")
    print(f"  Tanaka (2026)   : {float(TANAKA_UPPER):.15f}")
    print(f"  Improvement     : {float(R_upper - PMASTER_FRAC):+.15f} vs Master (elapsed {elapsed:.2f}s)")
    return R_upper, {
        "policy_file": policy_path.name,
        "M": M,
        "end_pos": -1,
        "support_words": N,
        "weight_sum": W_sum,
        "min_weight": int(min(weights)),
        "max_weight": int(max(weights)),
        "opp_orientation_surv": opp_surv_M,
        "S0": S0,
        "sum_S_0_to_28": num_a,
        "S29": S[M],
        "a_29_exact": f"{a_M.numerator}/{a_M.denominator}",
        "p_29_exact": f"{p_M.numerator}/{p_M.denominator}",
        "R_upper_exact": f"{R_upper.numerator}/{R_upper.denominator}",
        "R_upper_decimal": f"{float(R_upper):.15f}",
        "elapsed_s": round(elapsed, 3),
    }


def verify_lower_bound() -> tuple[Fraction, dict[str, object]]:
    t0 = time.time()
    M = 15
    D = 131072  # 2^17
    N = 1 << (M - 1)  # 16384
    cert_path = HERE / "cert_U_B15_int32.npy"
    U = np.load(cert_path)
    assert U.dtype == np.int32 and U.shape[1] == N, f"Unexpected U shape/dtype: {U.shape}, {U.dtype}"
    rank = U.shape[0]

    # Step 1: Verify bit-exactness of float64 BLAS DGEMM on U
    # By Cauchy-Schwarz, sum_k |U_{k,i} * U_{k,j}| <= ||U_i||_2 * ||U_j||_2 <= max_i ||U_i||_2^2.
    # Since every IEEE-754 float64 integer in [-2^53, 2^53] is exact, if max_i ||U_i||_2^2 < 2^52,
    # then every partial sum in ANY accumulation order of U^T U is an exact integer with zero ULP error!
    # Pre-check entry magnitudes to prevent adversarial int64 wraparound when squaring
    max_abs_u = int(np.max(np.abs(U.astype(np.int64))))
    assert max_abs_u < (1 << 26), f"Entry magnitude bound failed: {max_abs_u} >= 2^26"
    col_norm_sq = np.sum(U.astype(np.int64) ** 2, axis=0)
    max_cns = int(col_norm_sq.max())
    assert max_cns < (1 << 52), f"Exactness bound failed: {max_cns} >= 2^52"

    # Step 2: Build exact integer positions for all 2^(M-1) = 16,384 words
    words = np.arange(N, dtype=np.uint64) | (np.uint64(1) << (M - 1))
    pos = np.zeros((N, M + 1), dtype=np.int16)
    cur = np.zeros(N, dtype=np.int16)
    for t in range(M):
        bit = ((words >> (M - 1 - t)) & 1).astype(np.int16)
        cur = cur + (2 * bit - 1)
        pos[:, t + 1] = cur

    # Step 3: Blockwise compute exact integer m_int = min_{i,j} (D^2 * B4_{i,j} - 4 * (U^T U)_{i,j})
    U_f64 = U.astype(np.float64)
    D2 = D * D  # exact integer = 2^34 = 17,179,869,184
    min_val = None
    argmin_ij = (-1, -1)
    chunk = 512

    for i0 in range(0, N, chunk):
        i1 = min(N, i0 + chunk)
        pi = pos[i0:i1]  # (C, M+1)
        # Compute exact integer B4[i0:i1, :] = 4 * B_15[i0:i1, :]
        B4_blk = np.zeros((i1 - i0, N), dtype=np.int64)
        for a, b in [(1, 1), (1, -1), (-1, 1), (-1, -1)]:
            alive = np.ones((i1 - i0, N), dtype=bool)
            hit_sum = np.ones((i1 - i0, N), dtype=np.int16)
            for t in range(1, M):
                diff = a * pi[:, t : t + 1] - b * pos[None, :, t]
                alive &= diff < 2
                hit_sum += alive
            diff_M = a * pi[:, M : M + 1] - b * pos[None, :, M]
            alive_M = alive & (diff_M < 2)
            # 2 - diff_M is even >= 2 whenever alive_M is True
            res_d2 = np.where(alive_M, (2 - diff_M) >> 1, 0)
            B4_blk += hit_sum.astype(np.int64) + res_d2.astype(np.int64)

        # Bit-exact integer Gram block G_blk = U[:, i0:i1]^T @ U
        G_f64 = U_f64[:, i0:i1].T @ U_f64
        G_int = np.rint(G_f64).astype(np.int64)
        # Sanity check: G_f64 is ALREADY exact integers (zero fractional part!)
        assert np.array_equal(G_f64, G_int.astype(np.float64)), "Non-exact Gram entry detected!"

        # Exact int64 slack: D^2 * B4 - 4 * G_int (max ~ 2^34 * 120 ~ 2e12 << 2^63)
        slack = D2 * B4_blk - 4 * G_int
        local_idx = int(np.argmin(slack))
        lr, lc = divmod(local_idx, N)
        lv = int(slack[lr, lc])
        if min_val is None or lv < min_val:
            min_val = lv
            argmin_ij = (i0 + lr, lc)

    # Step 4: Pure-Python arbitrary-precision int cross-check on argmin_ij and 200 deterministic pairs
    def exact_pair_check(i: int, j: int) -> int:
        # Compute B4(i,j) and U[:,i] . U[:,j] in pure Python int
        pi_list = [int(x) for x in pos[i]]
        pj_list = [int(x) for x in pos[j]]
        b4 = 0
        for a, b in [(1, 1), (1, -1), (-1, 1), (-1, -1)]:
            hit = M
            alive = True
            for t in range(1, M + 1):
                if a * pi_list[t] - b * pj_list[t] >= 2:
                    hit = t
                    alive = False
                    break
            if alive:
                d = 2 + b * pj_list[M] - a * pi_list[M]
                assert d >= 2 and d % 2 == 0
                b4 += M + (d // 2)
            else:
                b4 += hit
        gram_ij = sum(int(U[k, i]) * int(U[k, j]) for k in range(rank))
        return D2 * b4 - 4 * gram_ij

    val_argmin_py = exact_pair_check(argmin_ij[0], argmin_ij[1])
    assert val_argmin_py == min_val, f"Pure-Python argmin mismatch: {val_argmin_py} != {min_val}"

    rng = np.random.default_rng(137)
    for _ in range(200):
        ri = int(rng.integers(0, N))
        rj = int(rng.integers(0, N))
        assert exact_pair_check(ri, rj) >= min_val

    R_lower = Fraction(min_val, 4 * D2)
    assert R_lower > HDVZ_LOWER, "Did not beat HDVZ 2008 lower bound!"
    assert R_lower > TANAKA_LOWER, "Did not beat Tanaka Dec 2026 lower bound!"

    elapsed = time.time() - t0
    print("\n=== [2] EXACT RATIONAL SOS LOWER BOUND VERIFIED ===")
    print(f"  Certificate     : {cert_path.name} (M={M}, N={N}, rank={rank}, D={D})")
    print(f"  Exactness check : max_col_norm_sq = {max_cns} < 2^52 ({1<<52}) -> 100% bit-exact")
    print(f"  Argmin pair     : {argmin_ij} (pure-Python int cross-checked: PASS)")
    print(f"  EXACT R_lower   : {R_lower.numerator} / {R_lower.denominator}")
    print(f"  Decimal R_lower : {float(R_lower):.15f}")
    print(f"  Tanaka (2026)   : {float(TANAKA_LOWER):.15f}")
    print(f"  HDVZ (2008) LB  : {float(HDVZ_LOWER):.15f}")
    print(f"  Improvement     : {float(R_lower - TANAKA_LOWER):+.15f} vs Tanaka, {float(R_lower - HDVZ_LOWER):+.15f} vs HDVZ (elapsed {elapsed:.2f}s)")
    return R_lower, {
        "certificate_file": cert_path.name,
        "M": M,
        "N": N,
        "rank": rank,
        "D": D,
        "entry_min": int(U.min()),
        "entry_max": int(U.max()),
        "max_col_norm_sq": max_cns,
        "exactness_threshold": 1 << 52,
        "min_int_slack": min_val,
        "argmin_pair": list(argmin_ij),
        "random_pairs_int_checked": 200,
        "R_lower_exact": f"{R_lower.numerator}/{R_lower.denominator}",
        "R_lower_decimal": f"{float(R_lower):.15f}",
        "elapsed_s": round(elapsed, 3),
    }


def _sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def main():
    parser = argparse.ArgumentParser(description="Verify dual exact-rational bounds for Alpern's symmetric rendezvous on a line.")
    parser.add_argument("--write-receipt", type=Path, default=None, help="Optional output path for JSON verification receipt.")
    args = parser.parse_args()

    R_upper, upper_info = verify_upper_bound()
    R_lower, lower_info = verify_lower_bound()
    assert R_lower < R_upper
    conj = Fraction(17, 4)
    hdvz_width = float(HDVZ_UPPER - HDVZ_LOWER)
    tanaka_width = float(TANAKA_UPPER - TANAKA_LOWER)
    combined_width = float(PMASTER_FRAC - TANAKA_LOWER)
    new_width = float(R_upper - R_lower)
    print("\n=== [3] COMBINED EXACT RATIONAL BRACKET FOR ALPERN'S RENDEZVOUS VALUE R ===")
    print(f"  HDVZ (2008) bracket   : [{float(HDVZ_LOWER):.12f}, {float(HDVZ_UPPER):.12f}]  (width = {hdvz_width:.12f}, {hdvz_width / new_width:.2f}x wider)")
    print(f"  Tanaka (2026) bracket : [{float(TANAKA_LOWER):.12f}, {float(TANAKA_UPPER):.12f}]  (width = {tanaka_width:.12f}, {tanaka_width / new_width:.2f}x wider)")
    print(f"  Best prior combined   : [{float(TANAKA_LOWER):.12f}, {float(PMASTER_FRAC):.12f}]  (width = {combined_width:.12f}, {combined_width / new_width:.2f}x wider)")
    print(f"  NEW exact bracket     : [{float(R_lower):.12f}, {float(R_upper):.12f}]  (width = {new_width:.12f})")
    print(f"  17/4 = 4.25 inside    : {R_lower <= conj <= R_upper} (gap below = {float(conj - R_lower):.8f}, gap above = {float(R_upper - conj):.8f})")
    if args.write_receipt is not None:
        args.write_receipt.parent.mkdir(parents=True, exist_ok=True)
        receipt = {
            "schema_version": 1,
            "status": "PASS",
            "verified_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
            "python_version": sys.version.split()[0],
            "numpy_version": np.__version__,
            "upper_bound": upper_info,
            "lower_bound": lower_info,
            "bracket": {
                "R_lower_exact": f"{R_lower.numerator}/{R_lower.denominator}",
                "R_upper_exact": f"{R_upper.numerator}/{R_upper.denominator}",
                "width_decimal": f"{new_width:.15f}",
                "contraction_vs_hdvz_2008": round(hdvz_width / new_width, 4),
                "contraction_vs_tanaka_2026": round(tanaka_width / new_width, 4),
                "contraction_vs_best_prior_combined": round(combined_width / new_width, 4),
                "conjecture_17_over_4_inside": bool(R_lower <= conj <= R_upper),
            },
            "artifact_sha256": {
                "policy_R29_int.tsv": _sha256_file(HERE / "policy_R29_int.tsv"),
                "cert_U_B15_int32.npy": _sha256_file(HERE / "cert_U_B15_int32.npy"),
            },
        }
        args.write_receipt.write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n", encoding="utf-8")
        print(f"  Wrote receipt   : {args.write_receipt}")
    print("ALL CHECKS PASSED (exit 0).")


if __name__ == "__main__":
    main()
