# Improved Exact-Rational Bounds and Lean 4 Continuous-to-Discrete Reduction for Alpern's Symmetric Rendezvous Value on the Line

[![GitHub Pages](https://img.shields.io/badge/GitHub%20Pages-Live%20Overview-38bdf8?style=flat-square&logo=github)](https://jrobert1430-cyber.github.io/symmetric-rendezvous-line-bounds/)
[![License: Apache-2.0 / CC-BY-4.0](https://img.shields.io/badge/License-Apache--2.0%20%2F%20CC--BY--4.0-4ade80?style=flat-square)](LICENSE)

**Author:** Josh Roberts  
**Live Overview:** [jrobert1430-cyber.github.io/symmetric-rendezvous-line-bounds](https://jrobert1430-cyber.github.io/symmetric-rendezvous-line-bounds/)  
**Manuscript:** [`paper/main.pdf`](paper/main.pdf) ([`paper/main.tex`](paper/main.tex), [`paper/references.bib`](paper/references.bib))  
**License:** Apache-2.0 (code, Lean 4 formalization, and certificates) / CC-BY-4.0 (manuscript prose)

> [!IMPORTANT]
> **Plain-English Bottom Line:** Using zero-float exact `int32`/`Fraction` Sum-of-Squares certificates and a `1,653`-line `sorry`-free Lean 4 continuous-to-discrete reduction, we pinch Alpern's symmetric rendezvous value $R$ on the line to **`[4.248908813926, 4.251882336737]`** (width `0.00297352...`, **`35.45×` narrower** than Han–Du–Vera–Zuluaga 2008 and **`98.89%`** of the lower gap to $17/4 = 4.25$ closed). Every bound is deterministically verified on CPU in ~30s with zero floating-point trust.

![Overview of Exact Rational Bounds and Lean 4 Reduction](figures/overview.svg)

Exact integer/`fractions.Fraction`-certified improvements on **both** endpoints of Alpern's (1995) symmetric rendezvous value $R$ on the real line (initial separation $2$, maximum speed $1$, conjectured by Han–Du–Vera–Zuluaga 2008 to equal $17/4 = 4.25$), together with a **1,653-LOC `sorry`-free Lean 4 continuous-to-discrete Borel-measurable reduction** (`lean/`):

$$\frac{36\,497\,848\,799}{8\,589\,934\,592} \;\le\; R \;\le\; \frac{42\,510\,684\,588\,825\,889}{9\,998\,085\,841\,071\,226}$$

$$4.248908813926\ldots \;\le\; R \;\le\; 4.251882336736\ldots \qquad (\text{width } = 0.00297352\ldots,\ \text{only } 0.001091 \text{ below } 17/4 = 4.25)$$

and non-circular directed-line lower bound:

$$R_U \;\ge\; \frac{9\,065\,043\,639}{2\,147\,483\,648} \;=\; 4.221239890437\ldots \;>\; \frac{4322}{1024}.$$

## Why This Matters ("So What?")

Three bottlenecks kept Alpern's symmetric rendezvous bracket wide and left continuous-to-discrete lower bounds dependent on an unformalized paper theorem:
1. **Negative-drift endpoint characterization on upper bounds:** Prior 24-step numerical renewal policies enforced return-home ($x_M = 0$, even $M$) blocks. Our endpoint characterization ($x_1 = +1,\, x_M = -d \le -1$) preserves distance $+2$ with **zero** opposite-orientation survival by the Intermediate Value Theorem, yielding an unconditional 29-step continuous-time renewal policy (`4.2518823367...`, `verify.py`).
2. **Overlapping 2-layer full-rank block + low-rank SOS & zero-leakage hierarchical $R_U$ injection (`verify_d19.py`):** Upgrading raw $d/2$ residuals (`4.236396767...` in `verify_adaptive.py`) with (a) exact joint 2-Lipschitz multi-orientation continuation, (b) non-circular directed-line bootstrap $R_U \ge 9065043639/2147483648$, (c) zero-leakage hierarchical subtree $R_U$ weights over an adaptive `10,632`-leaf tree (`depths 7..19`), and (d) overlapping `2× 256×256` full-rank block-diagonal + rank-`1,536` `int32` SOS factors ($D_q = 2^{17}$, Cauchy–Schwarz bit-exact `< 2^52`) jumps the exact zero-float lower bound to **`4.248908813926...`**—contracting Han–Du–Vera–Zuluaga (2008) by **`35.45×`** and closing **98.89%** of the lower gap from HDVZ to $17/4$ (and **97.86%** of the lower gap from Tanaka Dec. 2026 to $17/4$).
3. **Kernel-verified Lean 4 continuous-to-discrete Borel-measurable bridge (`lean/`, `1,653` LOC, `0 sorry`):** `lean/GridReduction.lean` (`882` LOC) resolves the subtle simultaneous-diagonal tie-breaking gap in HDVZ Theorem 2.1 via a closed-form non-recursive rotated-coordinate staircase `gridU` + 10-line rational Borel-measurability proof (`hitsCell_iff_exists_rat`), proving `rendezvousValue_ge_of_tree_bound` directly against arbitrary variable-depth adaptive `PrefixTree` matrices. `lean/opg-rendezvous-on-a-line.R1.H1.R1.lean` (`684` LOC) + `...R1.H1.R1.H1.lean` (`87` LOC) package the full reduction into `open-math-agents` with strictly `[propext, Classical.choice, Quot.sound]`.

**Explicit Honesty & Scope Boundaries:**
- **Exact certified vs. exploratory FP64 separation:** Our highest **zero-float exact `int32`/`Fraction` certified lower bound** is **`36497848799 / 8589934592 = 4.248908813926...`** (`verify_d19.py`, `exit 0`). Separately, an exploratory GPU optimization on a dual-guided depth-20 tree (`dualD20`, $N = 14{,}132$ leaves, global rank $r = 6{,}144$ + `2× 256×256` overlapping blocks) reached an **unquantized FP64 lower bound of `4.24917677`** (gap `0.000823` below `4.25`); that FP64 diagnostic is reported strictly separately from the exact rational certificates and is **not** claimed as zero-float certified.
- **Conjecture status:** Our exact bracket `[4.248908813926, 4.251882336737]` still strictly encloses $17/4 = 4.25$ (gap `0.001091` below, `0.001882` above), so settling $R = 17/4$ remains open.

## Headline Exact-Rational Comparison

| Source | Lower Bound | Upper Bound | Width | Gain (Ours, `D=19` Exact) |
|---|---:|---:|---:|---:|
| Han–Du–Vera–Zuluaga (2008) | `4.152000000` | `4.257400000` | `0.105400` | **`35.45×` narrower** |
| Rowland (Nov. 2026) | — | `4.253105483` | — | **`-0.001223` UB** |
| Master (Nov. 28, 2026) | — | `4.252998014` | — | **`-0.001116` UB** |
| Tanaka (Dec. 5, 2026, Lean 4) | `4.199000000` | `4.254520000` | `0.055520` | **`18.67×` narrower** |
| Best prior combined (Tanaka / Master) | `4.199000000` | `4.252998014` | `0.053998` | **`18.16×` narrower** |
| This work v1 — uniform `M = 15` (`verify.py`) | `4.231326970` | `4.251882337` | `0.020555` | `6.91×` narrower |
| This work v1 — adaptive `T ∈ [9, 20]` (`verify_adaptive.py`) | `4.236396767` | `4.251882337` | `0.015486` | `5.21×` narrower |
| **This work v2 — exact `D=19` overlapping SOS (`verify_d19.py`)** | **`4.248908814`** | **`4.251882337`** | **`0.002974`** | **Flagship exact bracket** |
| *Exploratory FP64 only (unquantized `dualD20`, `r = 6144`)* | *`4.24917677` (FP64)* | — | — | *Not zero-float certified* |

## Independent Verification

Requires Python 3 and `numpy`:

```bash
# Flagship v2 exact D=19 overlapping SOS + Stage A R_U (~30s CPU, zero float trust):
python3 verify_d19.py

# v1 baseline check (~11s): R29 upper bound + uniform M=15 lower bound:
python3 verify.py

# v1 adaptive prefix-tree check (~70s): depths 9..20 (N=20,956 leaves):
python3 verify_adaptive.py
```

## Assumptions, Verification & How to Challenge / Reproduce

1. **Zero-Float Binary64 DGEMM & `int64` Exactness (`verify_d19.py`, `verify.py`, `verify_adaptive.py`):**
   - Every certificate stores `int32` factors and checks the Cauchy–Schwarz column-norm bound `max ||col||_2^2 < 2^52` (`141,348,905,183`, `25,350,794,653`, and `24,011,800,123` in `D = 19`) so every partial sum in IEEE-754 `float64` DGEMM is an exact integer (`< 2^53`), verified entrywise for zero fractional part (`np.array_equal(G_f, G_int.astype(float64))`) plus explicit `int64` non-overflow guards (`< 2^62`).
   - **Audit / falsification hook:** Every script independently recomputes the global argmin `(i*, j*)` (`(862, 1241)` for `D = 19`, `(1933, 1934)` for `M = 15`, `(2880, 4061)` for `T <= 20`) and `200` stratified random pairs (`100` for Stage A `R_U`) in pure-Python arbitrary-precision `int` arithmetic. Any discrepancy in Kraft completeness (`sum 2^-(d_u - 1) = 1`), zero-leakage subtree weights, or integer slack immediately fails with a non-zero exit code.
2. **Upper-Bound Renewal Policy (`policy_R29_int.tsv`):**
   - Audited by `verify.py` for exact length `29`, `x_1 = +1`, `x_29 = -1`, integer weights in `[11001, 83320]` summing to `99,999,997`, and `opp_surv = 0` across all `51,840,000` signed pairs (`verify/verification_receipt.json`).
3. **Lean 4 Continuous-to-Discrete Bridge (`lean/`):**
   - Compiled with `-DautoImplicit=false -DrelaxedAutoImplicit=false`, `0 sorry`, and strictly standard axioms `[propext, Classical.choice, Quot.sound]` against `OMAStatements.S_opg_rendezvous_on_a_line` / `OMAReductions.R_opg_rendezvous_on_a_line_R1` (`open-math-agents` + Mathlib).
   - **What would challenge it:** Either a mismatch between `OMA.S_opg_rendezvous_on_a_line.rendezvousValue` and the classical Alpern definition, or a failure when checking `lean/GridReduction.lean` and the `OMA` reduction files inside an `open-math-agents` Lake workspace (`lake build` / `lake env lean`). Note that the finite `10,632 × 10,632` Gram evaluation itself is currently verified in standalone Python (`verify_d19.py`) rather than inside the Lean kernel.
4. **Repository Audits:** See [`audit/BLIND_CRITIC_AUDIT.md`](audit/BLIND_CRITIC_AUDIT.md), [`audit/MANUSCRIPT_QA_SIGNOFF.md`](audit/MANUSCRIPT_QA_SIGNOFF.md), and [`audit/CITATION_AUDIT.md`](audit/CITATION_AUDIT.md) for line-by-line QA signoff and citation verification.

## Files

- `paper/main.tex`, `paper/references.bib`, `paper/main.pdf` — Updated v2 self-contained arXiv-ready manuscript.
- `lean/` — `1,653` LOC `sorry`-free Lean 4 continuous-to-discrete Borel-measurable reduction (`GridReduction.lean`, `opg-rendezvous-on-a-line.R1.H1.R1.lean`, `opg-rendezvous-on-a-line.R1.H1.R1.H1.lean`, `lean/README.md`).
- `verify_d19.py` + `cert_RU_n12_int32.npz` (`1.1 MB`) + `cert_D19_blocks_int32.npz` (`13 MB`) + `cert_D19_U_int32.npz` (`37 MB`) — Flagship v2 exact integer/`Fraction` certificates (`R_U >= 4.221239890437...`, `R >= 4.248908813926...`).
- `verify.py`, `verify_adaptive.py`, `policy_R29_int.tsv`, `cert_U_B15_int32.npy`, `cert_adaptive_T20_int32.npz` — Preserved v1 exact certificates and verifiers.
- `figures/overview.svg`, `docs/index.html`, `docs/overview.svg` — Overview figure and GitHub Pages report.
- `verify/verification_receipt.json`, `audit/`, `FINDINGS.md`, `CITATION.cff`, `LICENSE`.

## AI-Assistance Disclosure

In preparing this research note, Lean 4 formalization, optimization experiments, exact verification code, and manuscript, the author used custom locally trained reasoning models and an automated verification harness developed by the author, alongside general-purpose large language model assistants (Gemini and Claude), to assist with literature cross-checking, Lean tactic engineering, solver prototyping, and manuscript editing. Every integer survival count, prefix-tree completeness check, Sum-of-Squares Gram bound, exact rational fraction, and inequality reported here is deterministically verified by the standalone scripts `verify_d19.py`, `verify.py`, and `verify_adaptive.py`, and every Lean 4 theorem was independently checked by the Lean 4 kernel with zero `sorry` and standard axioms only; no LLM or external service is required to run or verify any result.
