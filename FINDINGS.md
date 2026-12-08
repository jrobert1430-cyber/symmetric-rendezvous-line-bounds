# Technical Notes — Dual Exact-Rational Bounds for Alpern's Symmetric Rendezvous Value on the Line

**Headline Result:** Simultaneous **exact rational improvements** on **both** sides of Alpern's (1995) symmetric rendezvous value $R$ on the real line (initial separation $2$, maximum speed $1$):
$$\frac{568\,599\,549}{134\,217\,728} \;\le\; R \;\le\; \frac{42\,510\,684\,588\,825\,889}{9\,998\,085\,841\,071\,226}$$
$$4.236396767199039\ldots \;\le\; R \;\le\; 4.251882336736484\ldots \qquad (\text{width } = 0.015485569537)$$

This contracts the best prior combined public bracket $[4.199,\, 4.2529980139]$ (Tanaka Dec. 2026 / Master Nov. 28, 2026) by **$3.49\times$**, narrows Tanaka's Lean-verified interval $[4.199,\, 4.25452]$ (Palomar Registry `PALOMAR-2026-12-05-000052` v1) by **$3.59\times$**, and contracts the peer-reviewed benchmark interval $[4.1520,\, 4.2574]$ of Han–Du–Vera–Zuluaga (*Operations Research* 56(3):772–782, 2008) by **$6.81\times$** (with the uniform $M = 15$ baseline $R \ge 36{,}346{,}821{,}913 / 8{,}589{,}934{,}592 = 4.231326970388181\ldots$ retained for fast `~11s` verification via `verify.py`).

---

## 1. Continuous Problem Statement & Prior Art

- **Model:** Two indistinguishable players start at positions $0$ and $2$ on $\mathbb{R}$ with independent uniform unknown orientations $(a, b) \in \{+1, -1\}^2$, move along continuous $1$-Lipschitz paths $f, g : [0,\infty) \to \mathbb{R}$ with $f(0) = g(0) = 0$ drawn i.i.d. from a common Borel probability law $\mu$, and seek to minimize
  $$R \;=\; \inf_\mu \mathbb{E}_{(f,g)\sim \mu\otimes\mu}\!\left[\frac{1}{4}\sum_{(a,b)\in\{\pm 1\}^2} \inf\{t \ge 0 : a f(t) = 2 + b g(t)\}\right].$$
- **Prior benchmarks:**
  - **Han, Du, Vera, & Zuluaga (2008):** $4.1520 \le R \le 4.2574$, Theorem 1 continuous-to-step reduction, conjecture $R = 17/4 = 4.25$.
  - **Rowland (Nov. 2026):** $R \le 8502716049883161287 / 1999178267027596331 \approx 4.253105483447$ ($M = 24$ return-home).
  - **Master (Nov. 28, 2026):** $O(1/n)$ repeated-block convergence and $R \le 6073201717256563 / 1427981319870299 = 4.252998013873305\ldots$ ($M = 24$ return-home, $2{,}487$ words).
  - **Tanaka (Dec. 5, 2026, Lean 4.35.0):** $4199/1000 = 4.199 \le R_U \le R \le 425452/100000 = 4.25452$ ($n = 9$ exact integer Cholesky LB; $n = 18$, $372$-generator UB).

---

## 2. Certified Upper Bound (`policy_R29_int.tsv`: $R \le 4.251882336736484\ldots$)

### Negative-Drift Distance-Preserving Blocks ($x_1 = +1,\, x_M = -d \le -1$)
For any integers $M \ge 3$ and $1 \le d \le M - 2$ with $d \equiv M \pmod 2$, every distribution supported on $\{w \in \{\pm 1\}^M : x_1(w) = +1,\, x_M(w) = -d\}$ is distance-preserving with **zero opposite-orientation survival**:
1. $(a=+1, b=-1)$: at $t = 1$, $P_1(1) = 1 = 2 - 1 = P_2(1) \implies$ meets at $t = 1$.
2. $(a=-1, b=+1)$: at $t = M$, $P_2(M) - P_1(M) = 2 + (+1)(-d) - (-1)(-d) = 2 - 2d \le 0 \implies$ meets at some integer $t \le M$.
3. $a = b$: any surviving pair ends at $P_2(M) - P_1(M) = 2 + a(-d) - a(-d) = +2$. Re-flipping fresh independent fair coins at block boundaries yields an exact continuous-time renewal strategy with $R \le a_M / (1 - p_M)$.

- **Certified policy (`policy_R29_int.tsv`):** $M = 29$, $x_{29} = -1$, $3{,}600$ unique words, integer weights in $[11{,}001,\, 83{,}320]$ summing to $99{,}999{,}997$, `opp_surv = 0` across all $51{,}840{,}000$ signed pairs:
  $$a_{29} = \frac{42\,510\,684\,588\,825\,889}{9\,999\,999\,400\,000\,009}, \qquad p_{29} = \frac{1\,913\,558\,928\,783}{9\,999\,999\,400\,000\,009}, \qquad R \le \frac{42\,510\,684\,588\,825\,889}{9\,998\,085\,841\,071\,226}.$$

---

## 3. Certified Lower Bound (`cert_U_B15_int32.npy`: $R \ge 4.231326970388181\ldots$)

By Han–Du–Vera–Zuluaga (2008, Theorem 1) and first-step sign normalization ($w_1 = +1$, $N = 2^{M-1}$ prefixes), any pair surviving step $M$ at even separation $d = 2 + b y_M - a x_M \ge 2$ satisfies $T \ge M + d/2$ for every $1$-Lipschitz continuation, yielding $R \ge \min_{p \in \Delta^{N-1}} p^\top B_M p$ with $B_M = \frac{1}{4} \widetilde{B}_M$ and $\widetilde{B}_M(i, j) = 4 B_M(i, j) \in \mathbb{Z}_{>0}$.

For any $U \in \mathbb{Z}^{r \times N}$ and $D \in \mathbb{Z}_{>0}$,
$$p^\top B_M p \;=\; \left\|\frac{1}{D} U p\right\|_2^2 + p^\top\!\left(B_M - \frac{1}{D^2} U^\top U\right)\! p \;\ge\; \frac{\min_{i,j}\big(D^2 \widetilde{B}_M(i,j) - 4 (U^\top U)_{i,j}\big)}{4 D^2}.$$

- **Certified matrix (`cert_U_B15_int32.npy`):** $M = 15$, $N = 16{,}384$, rank $r = 192$, $D = 2^{17} = 131{,}072$, entries in $[-311{,}222,\, 216{,}913]$, found via Burer–Monteiro low-rank log-sum-exp homotopy on a single consumer GPU and integer quantization.
- **Bit-exactness guarantee:** $\max_i \|U_i\|_2^2 = 108{,}818{,}265{,}085 < 2^{37} \ll 2^{52} = 4{,}503{,}599{,}627{,}370{,}496$, guaranteeing by Cauchy–Schwarz that every partial sum of $U^\top U$ in IEEE-754 binary64 DGEMM is an exact integer with zero rounding error; verified with zero fractional parts across all $268{,}435{,}456$ entries plus pure-Python arbitrary-precision `int` checks at a global minimizer `(1933, 1934)` (`+---++++---++-+`, `+---++++---+++-`, tied by symmetry with `(1934, 1933)`) and `200` deterministic pairs:
  $$R \;\ge\; \frac{290\,774\,575\,304}{4 \cdot (2^{17})^2} \;=\; \frac{36\,346\,821\,913}{8\,589\,934\,592} \;=\; 4.231326970388181\ldots$$

---

## 4. Exploratory Numerical Diagnostics & Roadmap for Testing $R = 17/4$

*(Note: The diagnostics in this section are non-certified numerical solver observations separate from the exact certificates checked by `verify.py`.)*

- Unconstrained finite-horizon truncated optima $L_M$ computed via multi-start active-set SPG climb geometrically with $M$ and appear to cross $4.25$ near $M = 26$, motivating a systematic effort to test whether $R > 17/4$ rigorously.
- Under raw $d/2$ residual matrices $B_M$, the gap $R - \min_p p^\top B_M p$ decays geometrically ($\approx 0.020$ at $M = 15$), so crossing $4.25$ via naive dense $B_M$ would require $M \approx 23\text{--}24$ ($N = 2^{22}\text{--}2^{23}$).
- **Next steps to bridge $M = 15 \to 23+$:**
  1. Replace the pointwise $d/2$ residual lower bound with a sharper recursive/Markov continuation lower bound conditioned on post-$M$ separation $d$.
  2. Use dual SOS margins at intermediate horizons to provably prune dominated prefixes, reducing the effective branching factor below $2$.

---

## 5. Verification Receipt

```bash
python3 verify.py
```

Exits with code `0` in `~11s` and reproduces all exact rational fractions in `verify/verification_receipt.json`.
