# Improved Exact-Rational Bounds for Alpern's Symmetric Rendezvous Value on the Line

**Author:** Josh Roberts  
**Manuscript:** [`paper/main.pdf`](paper/main.pdf) ([`paper/main.tex`](paper/main.tex), [`paper/references.bib`](paper/references.bib))  
**License:** Apache-2.0 (code and certificates) / CC-BY-4.0 (manuscript prose)

Exact integer/`fractions.Fraction`-certified improvements on **both** endpoints of Alpern's (1995) symmetric rendezvous value $R$ on the real line (initial separation $2$, maximum speed $1$, conjectured by Han–Du–Vera–Zuluaga 2008 to equal $17/4 = 4.25$):

$$\frac{568\,599\,549}{134\,217\,728} \;\le\; R \;\le\; \frac{42\,510\,684\,588\,825\,889}{9\,998\,085\,841\,071\,226}$$

$$4.236396767199\ldots \;\le\; R \;\le\; 4.251882336736\ldots \qquad (\text{width } = 0.015485\ldots)$$

## Why This Matters ("So What?")

Two structural bottlenecks kept the known bracket for Alpern's symmetric rendezvous value wide:
1. **Negative-drift endpoint characterization on upper bounds:** Prior 24-step numerical renewal policies enforced return-home ($x_M = 0$, even $M$) blocks (while Master's Nov. 28, 2026 note also introduced odd blocks $n = 2m+3$ via an appended 3-step meeting rule). We give a simple endpoint characterization ($x_1 = +1,\, x_M = -d \le -1$) that automatically preserves distance $+2$ with **zero** opposite-orientation survival by the Intermediate Value Theorem, yielding a 29-step continuous-time renewal policy (`4.2518823367...`).
2. **Dense $O(N^3)$ SDP wall & exponential uniform-depth blowup on lower bounds:** Interior-point SDP relaxations of the $N = 2^{M-1}$ prefix quadratic program hit memory/compute limits around $M \approx 9\text{--}10$, and uniform horizon $M = 20$ has $2^{19} = 524{,}288$ leaves. We first exhibit a compact rank-192 uniform $M = 15$ ($N = 16{,}384$) exact integer Sum-of-Squares certificate (`4.2313269703...`, verified in `< 9s`), and then generalize to an **adaptive non-uniform prefix-tree SOS certificate** across depths $9\text{--}20$ with only $N = 20{,}956$ leaves (**$25.02\times$ smaller** than uniform $M=20$, compressed to `4.7 MB`), certifying `4.2363967671...` and closing **86.12%** of the lower gap from Han–Du–Vera–Zuluaga (2008) to $17/4$ (and **73.33%** of the lower gap from Tanaka Dec. 2026 to $17/4$).

**Explicit Boundary:** Our certified interval still strictly encloses $17/4 = 4.25$ (gap $0.013603$ below, $0.001882$ above), so settling $R = 17/4$ remains open. The upper bound is unconditionally valid directly in continuous time; both lower bounds use Han–Du–Vera–Zuluaga (2008, *Operations Research* 56(3):772–782, Theorem 1) for the continuous-to-step reduction and bound the undirected value $R$ (not the directed-line value $R_U$).

## Headline Exact-Rational Comparison

| Source | Lower Bound | Upper Bound | Width | Gain (Ours) |
|---|---:|---:|---:|---:|
| Han–Du–Vera–Zuluaga (2008) | `4.152000000` | `4.257400000` | `0.105400` | **`6.81×` narrower** |
| Rowland (Nov. 2026) | — | `4.253105483` | — | **`-0.001223` UB** |
| Master (Nov. 28, 2026) | — | `4.252998014` | — | **`-0.001116` UB** |
| Tanaka (Dec. 5, 2026, Lean 4) | `4.199000000` | `4.254520000` | `0.055520` | **`3.59×` narrower** |
| Best prior combined (Tanaka / Master) | `4.199000000` | `4.252998014` | `0.053998` | **`3.49×` narrower** |
| This work — uniform $M=15$ SOS (`verify.py`) | `4.231326970` | `4.251882337` | `0.020555` | `5.13×` vs HDVZ |
| **This work — adaptive $T \in [9,20]$ SOS (`verify_adaptive.py`)** | **`4.236396767`** | **`4.251882337`** | **`0.015486`** | **`+0.037397` LB** |

## Independent Verification

Requires Python 3 and `numpy`:

```bash
# Fast baseline check (~11s): R29 upper bound + uniform M=15 lower bound
python3 verify.py

# Flagship adaptive prefix-tree check (~70s): depths 9..20 (N=20,956 leaves, 439.15M pairs)
python3 verify_adaptive.py
```

Both scripts execute with **zero floating-point approximation in the certified bounds**:
- `verify.py` (`ALL CHECKS PASSED (exit 0)`):
  - Checks every word in `policy_R29_int.tsv` ($M=29$, $3{,}600$ words, $x_1 = +1$, $x_{29} = -1$, $\sum W = 99{,}999{,}997$, `opp_surv = 0` across all `51,840,000` signed pairs) in exact Python integer arithmetic.
  - Checks `cert_U_B15_int32.npy` ($192 \times 16{,}384$ `int32`, $D = 2^{17} = 131{,}072$), asserting $\max_i \|U_i\|_2^2 = 108{,}818{,}265{,}085 < 2^{52}$ (bit-exact classical IEEE-754 binary64 Gram guarantee by Cauchy–Schwarz) and pure Python `int` cross-checks at a global minimizer `(1933, 1934)` and `200` deterministic pairs.
- `verify_adaptive.py` (`ALL ADAPTIVE CHECKS PASSED (exit 0)`):
  - Constructs the explicit binary trie over all `20,956` leaves in `cert_adaptive_T20_int32.npz` (depths `9..20`), asserting prefix-freeness, $+1$ root prefix, zero missing internal branches, and exact partition measure `1`.
  - Asserts $\max|U| = 295{,}222 < 2^{26}$ and $\max_i \|U_i\|_2^2 = 121{,}226{,}276{,}485 < 2^{52}$, checks all `439,153,936` pairs in exact `int64` arithmetic under Cauchy–Schwarz bit-exactness, and independently cross-checks a global minimizer `(2880, 4061)` and `200` deterministic pairs in arbitrary-precision Python `int`.

A combined machine-readable checksum and verification receipt covering all three certificates is committed at `verify/verification_receipt.json` (do not overwrite it with `--write-receipt`, which writes the baseline `verify.py` subset only).

## Files

- `paper/main.tex`, `paper/references.bib`, `paper/main.bbl`, `paper/main.pdf` — Self-contained arXiv-ready manuscript.
- `verify.py` — Standalone exact integer/`Fraction` verifier (`policy_R29_int.tsv` + uniform `cert_U_B15_int32.npy`).
- `verify_adaptive.py` — Standalone exact integer/`Fraction` verifier for the flagship adaptive non-uniform prefix-tree SOS certificate (`cert_adaptive_T20_int32.npz`).
- `verify/verification_receipt.json` — Machine-readable verification receipt and SHA-256 certificate digests.
- `policy_R29_int.tsv` — Exact integer-weighted 29-step negative-drift renewal policy (`3,600` words).
- `cert_adaptive_T20_int32.npz` — Flagship exact integer adaptive prefix-tree SOS certificate (`192 × 20,956`, `int32`, depths `9..20`, `4.7 MB`).
- `cert_U_B15_int32.npy` — Uniform $M = 15$ exact integer rank-192 SOS certificate (`192 × 16,384`, `int32`).
- `FINDINGS.md` — Extended technical notes, exploratory finite-horizon diagnostics, and roadmap for $M \ge 23$.
- `CITATION.cff`, `LICENSE` — Citation metadata and Apache-2.0 license.

## AI-Assistance Disclosure

In preparing this research note, optimization experiments, exact verification code, and manuscript, the author used custom locally trained reasoning models and an automated verification harness developed by the author, alongside general-purpose large language model assistants (Gemini and Claude), to assist with literature cross-checking, solver prototyping, proof structuring, and manuscript editing. Every integer survival count, prefix-tree completeness check, Sum-of-Squares Gram bound, exact rational fraction, and inequality reported here is deterministically verified by the standalone scripts `verify.py` and `verify_adaptive.py`; no LLM or external service is required to run or verify any result.
