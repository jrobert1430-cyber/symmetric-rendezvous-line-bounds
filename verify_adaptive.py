#!/usr/bin/env python3
"""Independent exact-integer verifier for the adaptive non-uniform prefix-tree SOS lower bound.

Verifies `cert_adaptive_T20_int32.npz` (N = 20,956 leaves across depths 9..20, rank 192, D = 2^17):
  1. Explicit binary-trie completeness & prefix-freeness check (exact measure = 1 over {+1} x {±1}^ω).
  2. Cauchy-Schwarz bit-exactness bound (max|U| < 2^26 and max_i ||U_i||_2^2 < 2^52).
  3. Full N x N exact int64 residual-distance matrix B4_T minus 4 * U^T U check (zero fractional parts).
  4. Independent arbitrary-precision Python `int` cross-check at global argmin and 200 deterministic pairs.

Zero external dependencies beyond Python 3 standard library and NumPy.
"""
from __future__ import annotations

import time
from fractions import Fraction
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
CERT_PATH = HERE / "cert_adaptive_T20_int32.npz"
EXPECTED_FRAC = Fraction(568_599_549, 134_217_728)


def verify_adaptive_lower_bound(cert_path: Path = CERT_PATH) -> tuple[Fraction, dict[str, object]]:
    t0 = time.time()
    data = np.load(cert_path)
    codes = data["codes"]
    depths = data["depths"]
    U = data["U_int"]
    D = int(data["D"])
    N = int(len(codes))
    max_d = int(depths.max())
    min_d = int(depths.min())

    # 1. Explicit binary trie check: prefix-free, all start with +1, zero missing branches
    trie_children: dict[int, list[int]] = {}
    is_leaf: set[int] = set()
    next_id = 1
    for idx in range(N):
        c = int(codes[idx])
        dep = int(depths[idx])
        assert dep >= 1, f"Invalid depth {dep} at leaf {idx}"
        assert ((c >> (dep - 1)) & 1) == 1, f"Leaf {idx} does not start with +1"
        assert 0 <= c < (1 << dep), f"Leaf {idx} code out of range"
        node = 0
        for step in range(1, dep):
            assert node not in is_leaf, f"Prefix collision at leaf {idx}"
            bit = (c >> (dep - 1 - step)) & 1
            ch = trie_children.get(node)
            if ch is None:
                ch = [-1, -1]
                trie_children[node] = ch
            if ch[bit] == -1:
                ch[bit] = next_id
                next_id += 1
            node = ch[bit]
        assert node not in is_leaf and node not in trie_children, f"Duplicate/internal collision at leaf {idx}"
        is_leaf.add(node)

    for node, ch in trie_children.items():
        assert ch[0] != -1 and ch[1] != -1, f"Incomplete binary trie at internal node {node}"
    assert len(is_leaf) == N
    total_measure = sum(1 << (max_d - int(dep)) for dep in depths)
    assert total_measure == (1 << (max_d - 1)), "Exact leaf measure check failed"

    # 2. Bit-exact IEEE-754 binary64 Gram bound
    assert U.dtype == np.int32 and U.shape[1] == N, f"Unexpected U shape/dtype: {U.shape}, {U.dtype}"
    max_abs = int(np.max(np.abs(U.astype(np.int64))))
    assert max_abs < (1 << 26), f"Entry magnitude bound failed: {max_abs}"
    col_norm_sq = np.sum(U.astype(np.int64) ** 2, axis=0)
    max_cns = int(col_norm_sq.max())
    assert max_cns < (1 << 52), f"Cauchy-Schwarz exactness bound failed: {max_cns} >= 2^52"

    # 3. Exact positions table and chunked full N x N exact int64 slack check
    pos = np.zeros((N, max_d + 1), dtype=np.int16)
    for i in range(N):
        c = int(codes[i])
        dep = int(depths[i])
        x = 0
        for t in range(dep):
            bit = (c >> (dep - 1 - t)) & 1
            x += 1 if bit == 1 else -1
            pos[i, t + 1] = x
        if dep < max_d:
            pos[i, dep + 1 :] = x

    U_f64 = U.astype(np.float64)
    D2 = D * D
    min_int: int | None = None
    argmin_ij = (-1, -1)
    chunk = 512
    for i0 in range(0, N, chunk):
        i1 = min(N, i0 + chunk)
        pi = pos[i0:i1]
        di = depths[i0:i1]
        m_mat = np.minimum(di[:, None], depths[None, :]).astype(np.int16)
        B4 = np.zeros((i1 - i0, N), dtype=np.int64)
        for a, b in ((1, 1), (1, -1), (-1, 1), (-1, -1)):
            ap = a * pi
            bp = b * pos
            hit = np.full((i1 - i0, N), max_d + 1, dtype=np.int16)
            sep_at_m = np.zeros((i1 - i0, N), dtype=np.int16)
            for t in range(1, max_d + 1):
                diff = ap[:, t : t + 1] - bp[:, t : t + 1].T
                cond = (t <= m_mat) & (diff >= 2)
                hit = np.where((hit > max_d) & cond, t, hit)
                at_m = m_mat == t
                if np.any(at_m):
                    sep_at_m = np.where(at_m, np.abs(2 - diff), sep_at_m)
            surv = hit > max_d
            B4 += np.where(surv, m_mat.astype(np.int64) + (sep_at_m.astype(np.int64) // 2), hit.astype(np.int64))

        G = U_f64[:, i0:i1].T @ U_f64
        assert np.all(G == np.floor(G)), "Non-integer Gram entry detected"
        slack = D2 * B4 - 4 * G.astype(np.int64)
        bmin = int(slack.min())
        if min_int is None or bmin < min_int:
            min_int = bmin
            loc = int(np.argmin(slack))
            argmin_ij = (i0 + loc // N, loc % N)

    assert min_int is not None
    frac = Fraction(min_int, 4 * D2)

    # 4. Pure arbitrary-precision Python int cross-check at argmin + 200 deterministic pairs
    def b4_pure_py(i: int, j: int) -> int:
        m = min(int(depths[i]), int(depths[j]))
        total = 0
        for a in (1, -1):
            for b in (1, -1):
                met = None
                for t in range(1, m + 1):
                    if a * int(pos[i, t]) - b * int(pos[j, t]) >= 2:
                        met = t
                        break
                if met is not None:
                    total += met
                else:
                    sep = abs(2 + b * int(pos[j, m]) - a * int(pos[i, m]))
                    assert sep % 2 == 0 and sep >= 2
                    total += m + sep // 2
        return total

    rng = np.random.default_rng(12345)
    pairs = [argmin_ij] + [(int(rng.integers(0, N)), int(rng.integers(0, N))) for _ in range(200)]
    for idx_p, (ii, jj) in enumerate(pairs):
        b4 = b4_pure_py(ii, jj)
        dot = sum(int(U[k, ii]) * int(U[k, jj]) for k in range(U.shape[0]))
        val = D2 * b4 - 4 * dot
        if idx_p == 0:
            assert val == min_int, f"Argmin mismatch: {val} != {min_int}"
        else:
            assert val >= min_int, f"Sample pair ({ii},{jj}) below min_int: {val} < {min_int}"

    elapsed = time.time() - t0
    info: dict[str, object] = {
        "leaves": N,
        "rank": int(U.shape[0]),
        "min_depth": min_d,
        "max_depth": max_d,
        "D": D,
        "max_abs_entry": max_abs,
        "max_col_norm_sq": max_cns,
        "min_int_slack": min_int,
        "argmin": argmin_ij,
        "exact_fraction": f"{frac.numerator} / {frac.denominator}",
        "decimal": float(frac),
        "elapsed_sec": round(elapsed, 2),
    }
    return frac, info


def main() -> None:
    frac, info = verify_adaptive_lower_bound()
    print("=== EXACT ADAPTIVE PREFIX-TREE SOS LOWER BOUND VERIFIED ===")
    print(f"  Certificate     : {CERT_PATH.name} (N={info['leaves']} leaves, depths {info['min_depth']}..{info['max_depth']}, rank={info['rank']}, D={info['D']})")
    print(f"  Prefix tree     : 100% prefix-free, all start with +1, 0 missing branches, measure = 1")
    print(f"  Exactness check : max_col_norm_sq = {info['max_col_norm_sq']} < 2^52 -> 100% bit-exact")
    print(f"  Argmin pair     : {info['argmin']} (pure-Python int cross-checked: PASS)")
    print(f"  EXACT R_lower   : {frac.numerator} / {frac.denominator}")
    print(f"  Decimal R_lower : {float(frac):.15f}")
    print(f"  Elapsed         : {info['elapsed_sec']}s")
    assert frac == EXPECTED_FRAC, f"Expected {EXPECTED_FRAC}, got {frac}"
    print("ALL ADAPTIVE CHECKS PASSED (exit 0).")


if __name__ == "__main__":
    main()
