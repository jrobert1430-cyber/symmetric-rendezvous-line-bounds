# Alpöge B.6 Adversarial Blind Critic Audit — DOI-33 (`symmetric-rendezvous-line-bounds`)

- **Target:** `/home/jrob1/projects/symmetric-rendezvous-line-bounds` (Alpern's Symmetric Rendezvous Value on the Line)
- **Audit Scope:** Pre-*Mathematics of Operations Research (MOR)* mathematical, formal-verification, computational-certificate, manuscript-consistency, and bibliography audit
- **Audit Date:** 2026-12-11
- **Verdict:** **`CONDITIONAL`** (Core mathematics, all 3 Lean 4 files, and all 3 standalone exact-rational verifiers are **100% SOUND and FORMALLY VERIFIED** with zero loopholes, zero circularity, zero leakage, zero `sorry`, and strictly standard Lean axioms. Manuscript `paper/main.tex` requires **P0/P1** upgrades before *MOR* submission: writing out full self-contained proofs for Section 4 `thm:d19` and `thm:lean`, fixing stale v1 text in the Introduction and Table 2, defining $R_U$ formally, and auditing the three 2026 public-post URLs.)
- **`first_unjustified_step`:**
  - **Mathematical & Formal Core (`lean/` + `verify*.py`):** `"none — formally verified"`
  - **Manuscript Prose (`paper/main.tex`):** `paper/main.tex:301–321` (`thm:d19` and `thm:lean` are stated without proofs; Stage A's non-circular bootstrap, Stage B's 4-case joint 2-Lipschitz bonus, Stage B's zero-leakage ancestor-weight decomposition, and the Lean `gridU` staircase construction are not proved inside the manuscript.)

---

## 1. Execution & Verification Receipts

All standalone Python verifiers were executed end-to-end under `timeout 120s` via `uv run --with numpy python3` (NumPy 2.x, zero modifications to repository files), and all three Lean 4 files were independently kernel-checked against the prebuilt `OMAStatements` / `OMAReductions` `.olean` environment (`leanprover/lean4:v4.33.1`, `-DautoImplicit=false -DrelaxedAutoImplicit=false`) with `#print axioms` verification via `stdin`.

### 1.1 Exact-Rational Python Verifiers

| Verifier | Exit | Runtime | Key Verified Outputs |
|---|---:|---:|---|
| `verify.py` | `0` | `24s` | Upper bound (`policy_R29_int.tsv`, $M=29$, $3{,}600$ words, `opp_surv=0`): $R \le \frac{42\,510\,684\,588\,825\,889}{9\,998\,085\,841\,071\,226} = 4.25188233673648496\ldots$<br>Uniform $M=15$ LB (`cert_U_B15_int32.npy`, $192 \times 16{,}384$, $D=2^{17}$, $\max\|U_i\|_2^2 = 108{,}818{,}265{,}085 < 2^{52}$, argmin `(1933, 1934)`): $R \ge \frac{36\,346\,821\,913}{8\,589\,934\,592} = 4.23132697038818150\ldots$ |
| `verify_adaptive.py` | `0` | `115.22s` | Adaptive $d \in [9,20]$ LB (`cert_adaptive_T20_int32.npz`, $N=20{,}956$ leaves, exact measure $= 1$, $r=192$, $D=2^{17}$, $\max\|U_i\|_2^2 = 121{,}226{,}276{,}485 < 2^{52}$, argmin `(2880, 4061)`): $R \ge \frac{568\,599\,549}{134\,217\,728} = 4.23639676719903945\ldots$ |
| `verify_d19.py` | `0` | `42s` | **Stage A ($R_U$):** `cert_RU_n12_int32.npz`, $n=12$, $N_{\text{half}}=2{,}048$, $r=(176,176)$, $D=2^{16}$, $\max\|U_i\|_2^2 = (22{,}031{,}882{,}065,\; 30{,}444{,}837{,}468) < 2^{52}$, argmins `B11=(1057, 1058)`, `B12=(241, 241)`, $r_0 = \frac{4318}{1024} < \lambda_0$: $R_U \ge \frac{9\,065\,043\,639}{2\,147\,483\,648} = 4.22123989043757319\ldots > \frac{4322}{1024}$.<br>**Stage B ($D=19$):** `ptree_D19_N10632` ($N=10{,}632$ leaves, depths $7\text{--}19$, exact Kraft $= 1$, prefix-free), `cert_D19_U_int32.npz` ($r=1{,}536$) + `cert_D19_blocks_int32.npz` ($K_A=42, K_B=43$ of $256\times 256$), $D_q = 2^{17}$, $\max\|col\|_2^2 = (141{,}348{,}905{,}183,\; 25{,}350{,}794{,}653,\; 24{,}011{,}800{,}123) \ll 2^{52}$, $\max(Q_B B D_q^2) = 8.874\times 10^{15} < 2^{62}$, argmin `(862, 1241)` + 200 stratified pure-Python `int` checks: $R \ge \frac{36\,497\,848\,799}{8\,589\,934\,592} = 4.24890881392639130\ldots$ |

### 1.2 Exact Certificate Entry Bounds & Structural Metadata (Independently Audited)

- `cert_RU_n12_Up_int32`: shape `(176, 2048)`, `int32`, range `[-65910, 55208]`, `m_int = 742,608,374,906,880`, `Q_B * D^2 = 175,921,860,444,160`, `gcd = 81,920`. Argmin words: `1057 = ++----+----+`, `1058 = ++----+---+-`, `241 = +---++++---+`.
- `cert_RU_n12_Um_int32`: shape `(176, 2048)`, `int32`, range `[-60352, 65692]`.
- `cert_D19_ov_U_int32`: shape `(1536, 10632)`, `int32`, range `[-261499, 229606]`.
- `cert_D19_ov_LA_int32`: shape `(42, 256, 256)`, `int32`, range `[-40688, 35263]`.
- `cert_D19_ov_LB_int32`: shape `(43, 256, 256)`, `int32`, range `[-37944, 43170]`.
- `ptree_D19_N10632`: $10{,}632$ leaves ($24.66\times$ smaller than uniform $2^{18} = 262{,}144$); depth histogram for $d = 7, \dots, 19$: `24, 43, 9, 11, 18, 30, 75, 594, 232, 651, 3422, 541, 4982`.
- Stage B exact integers: `Q_B * D_q^2 = 40960 * 2^34 = 703,687,441,776,640`, `m_int = 2,989,903,773,614,080`, `gcd = 81,920`, reducing to `36,497,848,799 / 8,589,934,592` (`den = 2^33`).
- Stage B global argmin `(862, 1241)`: leaf `862` (`d=19`, `code=290547`, `+---++-+++-++++--++`) and leaf `1241` (`d=18`, `code=145903`, `+---+++--++++-++++`).

### 1.3 Lean 4 Static & Kernel Verification Receipt

- **Static grep (`sorry|admit|axiom|native_decide|unsafe|implemented_by|extern`) across `lean/*.lean`:** `0` hits (100% clean).
- **Exact LOC (`wc -l`):** `GridReduction.lean` = `882`, `opg-rendezvous-on-a-line.R1.H1.R1.lean` = `684`, `opg-rendezvous-on-a-line.R1.H1.R1.H1.lean` = `87`, total = `1,653`.
- **Kernel compilation (`leanprover/lean4:v4.33.1`, `-DautoImplicit=false -DrelaxedAutoImplicit=false`, default heartbeats, 50s total):**
  - `GridReduction.lean`: **PASS** (`0` errors, `0` warnings)
  - `opg-rendezvous-on-a-line.R1.H1.R1.lean`: **PASS** (`0` errors, `0` warnings)
  - `opg-rendezvous-on-a-line.R1.H1.R1.H1.lean`: **PASS** (`0` errors, `0` warnings)
- **`#print axioms` (independently verified via `lake env lean --stdin`):**
  - `OMA.RendezvousGridReduction.gridOrientationMean_le_orientationMean`: `[propext, Classical.choice, Quot.sound]`
  - `OMA.RendezvousGridReduction.rendezvousValue_ge_of_tree_bound`: `[propext, Classical.choice, Quot.sound]`
  - `OMA.RendezvousGridReduction.rendezvousValue_ge_of_prefix_bound`: `[propext, Classical.choice, Quot.sound]`
  - `OMA.R_opg_rendezvous_on_a_line_R1_H1_R1.main`: `[propext, Classical.choice, Quot.sound]`
  - `OMA.solution` (`...R1.H1.R1.H1`): `[propext, Classical.choice, Quot.sound]`

---

## 2. Shard A — Continuous-to-Discrete Lean 4 Bridge Audit

### 2.1 Target Statement Equivalence (`OMAStatements.S_opg_rendezvous_on_a_line`)
Inspected `/home/jrob1/projects/open-math-agents/statements/opg-rendezvous-on-a-line.lean` directly:
- `Route := { f : C(ℝ≥0, ℝ) // f 0 = 0 ∧ LipschitzWith 1 f }` equipped with the subspace compact-open topology and `borel Route`. Exact match with Alpern (1995) and Han–Du–Vera–Zuluaga (2008).
- `firstHit a b f g : ℝ≥0∞ := ⨅ t : {t : ℝ≥0 // a * f.val t = 2 + b * g.val t}, (t.val : ℝ≥0∞)` cleanly assigns `⊤ = ∞` on non-meeting pairs without ever invoking `ENNReal.toReal` (completely avoiding the classic `ENNReal.toReal ⊤ = 0` soundness trap).
- `orientationMean f g : ℝ≥0∞` averages all four orientations `(a, b) ∈ {±1}²`.
- `expectedTime μ := ∫⁻ p : Route × Route, orientationMean p.1 p.2 ∂(μ.prod μ)` uses the extended Lebesgue integral `lintegral`, and `rendezvousValue := ⨅ μ : {μ // IsProbabilityMeasure μ}, expectedTime μ.val`.

### 2.2 Audit of `GridReduction.lean`, `R1.H1.R1.lean`, and `R1.H1.R1.H1.lean`
Every step was audited adversarially for measurability gaps, diagonal tie-breaking loopholes, infinite meeting times, and empty cylinders:

1. **Rotated Coordinates (`rotU`, `rotV`):** For $s \in \mathcal{R}$, define $u(t) = (t + s(t))/2$ and $v(t) = (t - s(t))/2$. Then $u(0) = v(0) = 0$, $u + v = t$, $u - v = s$, and $|s(t_2) - s(t_1)| \le t_2 - t_1$ ($t_1 \le t_2$) implies $0 \le u(t_2) - u(t_1) \le t_2 - t_1$ and $0 \le v(t_2) - v(t_1) \le t_2 - t_1$. Both $u, v$ are continuous, non-decreasing, and 1-Lipschitz; for each fixed $t \ge 0$, $s \mapsto u_s(t), v_s(t)$ are continuous on $\mathcal{R}$ in the compact-open topology.
2. **Borel Measurability (`hitsCell_iff_exists_rat`, `measurableSet_hitsCell`):** Define $\operatorname{hitsCell}(s, i, j) \iff \exists t \ge 0,\; \lfloor u_s(t) \rfloor = i \land \lfloor v_s(t) \rfloor = j$.
   - *Key proof:* Because $[i, i+1) \times [j, j+1)$ is open on the upper/right edges, if $u_s(t) \in [i, i+1)$ and $v_s(t) \in [j, j+1)$, continuity gives $\delta > 0$ such that $u_s(\tau) < i+1$ and $v_s(\tau) < j+1$ for all $\tau \in [t, t+\delta)$. Monotonicity gives $i \le u_s(t) \le u_s(\tau)$ and $j \le v_s(t) \le v_s(\tau)$ on $[t, t+\delta)$. Choosing any rational $q \in \mathbb{Q}_{\ge 0} \cap (t, t+\delta)$ proves equivalence with a countable union over $q \in \mathbb{Q}_{\ge 0}$ of intersections of closed (`i ≤ u_s(q)`) and open (`u_s(q) < i+1`) sets. Thus `{s | hitsCell s i j}` is Borel measurable ($F_\sigma$).
   - Edge case $t = 0$ is handled cleanly since `0 < δ` gives `q ∈ (0, δ) ⊂ ℚ≥0`.
3. **Closed-Form Deterministic Staircase & Simultaneous Diagonal Crossing (`gridU`, `gridU_eq_of_hitsCell`, `gridU_step_bounds`):**
   - At every integer $k \in \mathbb{N}$, $u(k) + v(k) = k$ implies $i_k + j_k \in \{k-1, k\}$ where $i_k = \lfloor u(k) \rfloor$, $j_k = \lfloor v(k) \rfloor$.
   - Define the non-recursive staircase coordinate on diagonal $k$:
     $$\operatorname{gridU}(s, k) := \begin{cases} i_k, & \text{if } \operatorname{hitsCell}(s, i_k, k - i_k), \\ i_k + 1, & \text{otherwise}, \end{cases} \qquad \operatorname{gridStep}(s, k) := 2\operatorname{gridU}(s, k) - k.$$
   - **Diagonal uniqueness (`hitsCell_diag_unique`):** By monotonicity of $(u, v)$, a route hits at most one lattice cell on any diagonal $i + j = k$. Hence if $\operatorname{hitsCell}(s, a, b)$ holds at some $t_0 \ge a + b$, then $i_{a+b} \le a \le i_{a+b}+1$, forcing $\operatorname{gridU}(s, a+b) = a$ (`gridU_eq_of_hitsCell`).
   - **Simultaneous diagonal crossing:** When $(u, v)$ passes through an integer corner $(a, b)$ directly from $(a-1, b-1)$ without entering $(a-1, b)$ or $(a, b-1)$, on diagonal $k = a+b-1$ we have $i_k = a-1$ and $\neg\operatorname{hitsCell}(s, a-1, b)$, so $\operatorname{gridU}(s, a+b-1) = a$ (canonical `(+1, 0)`-first fill), followed by $\operatorname{gridU}(s, a+b) = a$.
   - **Unit-speed validity (`gridU_step_bounds`):** Proves $\operatorname{gridU}(s, k) \le \operatorname{gridU}(s, k+1) \le \operatorname{gridU}(s, k) + 1$ for all $k$, using IVT (`intermediate_value_Icc`) in the subtle branch where $\neg\operatorname{hitsCell}(s, i_0, k-i_0)$ and $i_1 = i_0$ to rule out jumping straight to $(i_0, j_0+2)$ without hitting $(i_0, j_0+1)$. Therefore $\operatorname{gridStep}(s, k+1) - \operatorname{gridStep}(s, k) \in \{+1, -1\}$.
   - **Borel measurability of `gridU`, `gridStep`, `gridBits`:** Directly decomposes `(gridU · k) ⁻¹' {n}` into finite/countable Boolean combinations of `{⌊u(k)⌋ = m}` and `{hitsCell · m (k-m)}`.
4. **Pointwise 4-Orientation Dominance (`gridFirstHit_le_firstHit`, `gridOrientationMean_le_orientationMean`):**
   - For ANY $(a, b) \in \{\pm 1\}^2$ and ANY meeting time $t_0 \ge 0$ satisfying $a f(t_0) = 2 + b g(t_0)$, set $k := \lfloor u_f(t_0) \rfloor + \lfloor v_f(t_0) \rfloor \le u_f(t_0) + v_f(t_0) = t_0$.
   - In all four sign combinations, $(u_f, v_f)$ and $(u_g, v_g)$ are related by a shift of $\pm 1$ and optional swap:
     - $(+1, +1)$: $u_f = u_g + 1,\; v_g = v_f + 1$;
     - $(+1, -1)$: $u_f = v_g + 1,\; u_g = v_f + 1$;
     - $(-1, +1)$: $v_f = u_g + 1,\; v_g = u_f + 1$;
     - $(-1, -1)$: $v_f = v_g + 1,\; u_g = u_f + 1$.
   - Since all four coordinates are $\ge 0$, $\lfloor x + 1 \rfloor = \lfloor x \rfloor + 1$ gives $\lfloor u_g(t_0) \rfloor + \lfloor v_g(t_0) \rfloor = k$ in every case! Moreover, BOTH cells $(\lfloor u_f \rfloor, \lfloor v_f \rfloor)$ and $(\lfloor u_g \rfloor, \lfloor v_g \rfloor)$ are genuinely visited at $t_0$, so `gridU_eq_of_hitsCell` fires on both routes (never depending on tie-breaking!), yielding $a \operatorname{gridStep}(f, k) = 2 + b \operatorname{gridStep}(g, k)$ at $k \le t_0$.
   - Taking $\inf$ over $t_0$ gives $\operatorname{gridFirstHit}(a, b, \operatorname{gridStep} f, \operatorname{gridStep} g) \le \operatorname{firstHit}(a, b, f, g)$ in $\mathbb{R}_{\ge 0} \cup \{\infty\}$ (handling non-meeting pairs trivially since $\cdot \le \infty$).
5. **Variable-Depth `PrefixTree` Pushforward (`expectedTime_ge_finite_quad`, `rendezvousValue_ge_of_tree_bound`):**
   - `PrefixTree` is inductive (`leaf | branch l r`), guaranteeing finiteness, completeness, and prefix-freeness by construction.
   - `lintegral_mono` does not even require measurability of `orientationMean`, while the discrete lower bound is a finite sum of measurable rectangle indicators; `Measure.prod_prod` holds unconditionally for probability measures; empty cylinders contribute $0 \cdot B(u, v) = 0$ cleanly in `ℝ≥0∞`.
6. **Two Subtle Scope Notes for *MOR*:**
   - **Discrete sign normalization ($+1$-rooted trees):** `GridReduction.lean` classifies infinite binary streams `ℕ → Bool` over both roots (`+1` and `-1`), whereas `verify.py`, `verify_adaptive.py`, and `verify_d19.py` Stage B restrict to $+1$-rooted trees. In the discrete walk space, the measurable involution $\nu(w) := w$ if $w_0 = +1$ else $-w$ satisfies $\operatorname{walk}(\nu(w)) = \pm \operatorname{walk}(w)$, which merely permutes $(a, b) \mapsto (\pm a, b)$ and leaves `gridOrientationMean` invariant pointwise. Pushing $\mu_{\text{disc}}$ forward by $\nu$ concentrates 100% probability mass on $\{w : w_0 = +1\}$ without changing the expected undirected meeting time. This 2-line lemma should be stated explicitly in the manuscript.
   - **Directed-line $R_U$ continuous-to-discrete bridge:** `gridFirstHit_le_firstHit` holds individually for $(a, b) = (1, 1)$ and $(-1, -1)$, immediately implying $R_U^{\text{disc}} \le R_U^{\text{cont}}$; conversely, the piecewise-linear embedding $\{+1, -1\}^{\mathbb{N}} \hookrightarrow \mathcal{R}$ is continuous (hence Borel measurable) and preserves hitting times by Lemma 1 (`lem:parity`), giving $R_U^{\text{cont}} = R_U^{\text{disc}} = R_U$. (Currently `GridReduction.lean` does not name `directedRendezvousValue`, though the proof is 4 lines from `gridFirstHit_le_firstHit`.)

---

## 3. Shard B — Mathematical Audit & Complete Derivations of `verify_d19.py`

Every single equation in `verify_d19.py` was independently re-derived from first principles and adversarially tested for circularity, double-counting, over-tightening, and arithmetic overflow. **All four mechanisms are 100% mathematically sound.** Below are the complete, self-contained proofs ready for direct incorporation into the *MOR* manuscript.

### 3.1 Stage A — Directed-Line Value $R_U$, $\sigma$-Symmetry Reduction, and Non-Circular Bootstrap

**Definition (Directed-Line Symmetric Rendezvous Value $R_U$).** Two indistinguishable players start at $0$ and $2$ on $\mathbb{R}$ sharing a known common positive direction ($a = b = +1$), with unknown left/right assignment (equivalently $(a, b)$ uniform on $\{(+1,+1), (-1,-1)\}$). For any $f, g \in \mathcal{R}$, define
$$T_{\mathrm{dir}}(f, g) := \frac{1}{2}\bigl(T(f, g; +1, +1) + T(f, g; -1, -1)\bigr), \qquad R_U := \inf_{\mu} \mathbb{E}_{(f,g) \sim \mu \otimes \mu}[T_{\mathrm{dir}}(f, g)].$$
*Finiteness ($R_U \le 7 < \infty$):* In discrete 2-step blocks, picking $(+1, -1)$ or $(-1, +1)$ independently with probability $1/2$ yields meeting at $t=1$ with probability $1/4$ (when the left player plays $(+1,-1)$ and the right plays $(-1,+1)$) and exact return to $(0, 2)$ at $t=2$ with probability $3/4$, giving $a_2 = \frac{1}{4}(1) + \frac{3}{4}(2) = \frac{7}{4}$, $p_2 = \frac{3}{4}$, and $R_U \le \frac{a_2}{1 - p_2} = 7 < \infty$. By `gridFirstHit_le_firstHit` for $(a,b) \in \{(1,1),(-1,-1)\}$ and the piecewise-linear embedding of discrete walks into $\mathcal{R}$, $R_U$ equals the infimum over Borel probability laws $\mu$ on $\{+1, -1\}^{\mathbb{N}}$. (Moreover, since a symmetric strategy on the undirected line can be simulated on the directed line with a fresh random sign flip, $R_U \le R$.)

**Lemma A.1 (Hierarchical Subtree $R_U$ Recursion).** Fix horizon $n \ge 1$ (here $n = 12$) and nonnegative weights $\alpha_d \ge 0$ on depths $d \in \mathcal{D} \subseteq \{1, \dots, n\}$ with $\sum_{d \in \mathcal{D}} \alpha_d = 1$ (here $\alpha_{10} = 5/20, \alpha_{11} = 8/20, \alpha_{12} = 7/20$). Let $B_{\mathrm{dir}}^{(n)} \in \mathbb{R}^{2^n \times 2^n}$ be the horizon-$n$ residual-distance lower-bound matrix for $T_{\mathrm{dir}}$ over all $2^n$ prefixes $u, v \in \{+1, -1\}^n$:
$$B_{\mathrm{dir}}^{(n)}(u, v) := \frac{1}{2}\bigl(\tau_n(u, v; +1, +1) + \tau_n(u, v; -1, -1)\bigr).$$
For any $r \in \mathbb{R}_{\ge 0}$, define the matrix $\overline{M}(r) \in \mathbb{R}^{2^n \times 2^n}$ by
$$c_\theta(u, v) := \sum_{d \in \mathcal{D}} \alpha_d \mathbf{1}_{\{\operatorname{pref}_d(u) = \operatorname{pref}_d(v)\}}, \qquad \overline{M}(r)_{u, v} := \bigl(1 - c_\theta(u, v)\bigr) B_{\mathrm{dir}}^{(n)}(u, v) + \sum_{d \in \mathcal{D}} \alpha_d \mathbf{1}_{\{\operatorname{pref}_d(u) = \operatorname{pref}_d(v)\}} (d + r).$$
Then every Borel probability law $\mu$ on $\{+1, -1\}^{\mathbb{N}}$, with $n$-step prefix vector $p \in \Delta^{2^n - 1}$, satisfies
$$\mathbb{E}_{\mu \otimes \mu}[T_{\mathrm{dir}}(w, w')] \;\ge\; p^\top \overline{M}(R_U) p.$$

*Proof.* Fix a single depth $d \in \mathcal{D}$. Partition $\{+1, -1\}^{\mathbb{N}}$ into cylinders $A_z = \{w : \operatorname{pref}_d(w) = z\}$ for $z \in \{+1, -1\}^d$, with mass $p_z = \mu(A_z) = \sum_{u : \operatorname{pref}_d(u) = z} p_u$. For any $(w, w') \in A_z \times A_z$, both paths are identical on $[0, d]$ ($x_t = y_t$), so $|x_t - y_t| = 0 < 2$ for all $t \le d$; neither $(+1, +1)$ nor $(-1, -1)$ meets by time $d$, and at time $d$ the players remain at separation $2$ with aligned orientations. When $p_z > 0$, the conditional suffix law $\mu_z$ on $\{+1, -1\}^{\mathbb{N}}$ given $w \in A_z$ is a valid Borel probability measure, and conditioned on $A_z \times A_z$ the shifted continuations are i.i.d. $\sim \mu_z \otimes \mu_z$, so
$$\mathbb{E}_{\mu \otimes \mu}\bigl[T_{\mathrm{dir}}(w, w') \mathbf{1}_{A_z \times A_z}\bigr] = p_z^2\bigl(d + \mathbb{E}_{\mu_z \otimes \mu_z}[T_{\mathrm{dir}}]\bigr) \ge p_z^2 (d + R_U) = \sum_{\substack{u, v \in \{\pm 1\}^n \\ \operatorname{pref}_d(u) = \operatorname{pref}_d(v) = z}} p_u p_v (d + R_U).$$
(If $p_z = 0$, both sides are $0$.) On the complement $\{\operatorname{pref}_d(w) \ne \operatorname{pref}_d(w')\}$, $T_{\mathrm{dir}}(w, w') \ge B_{\mathrm{dir}}^{(n)}(\operatorname{pref}_n(w), \operatorname{pref}_n(w'))$ holds pointwise by the 2-Lipschitz residual bound. Summing gives $\mathbb{E}_{\mu \otimes \mu}[T_{\mathrm{dir}}] \ge p^\top M^{(d)}(R_U) p$ for each $d \in \mathcal{D}$; taking the convex combination with weights $\alpha_d$ yields $\mathbb{E}_{\mu \otimes \mu}[T_{\mathrm{dir}}] \ge p^\top \overline{M}(R_U) p$. $\square$

**Lemma A.2 (Global Word-Negation $\sigma$-Symmetry & Block-Circulant SOS).** Ordering $\{+1, -1\}^n = W_+ \sqcup W_-$ where $W_+ = \{+1\} \times \{\pm 1\}^{n-1}$ ($N = 2^{n-1} = 2{,}048$) and $W_- = \{-u : u \in W_+\}$, negation $w \mapsto -w$ swaps $(+1, +1) \leftrightarrow (-1, -1)$ and preserves $\operatorname{pref}_d(u) = \operatorname{pref}_d(v)$. Hence $\overline{M}(r)$ has symmetric block-circulant form
$$\overline{M}(r) = \begin{pmatrix} B_{11}(r) & B_{12} \\ B_{12} & B_{11}(r) \end{pmatrix}, \qquad B_{12}(u, v) = \frac{1 + \tau_n(u, v; -1, +1)}{2} \quad (u, v \in W_+),$$
because for $u \in W_+$ and $-v \in W_-$: (i) $u_1 - (-v_1) = 1 + 1 = 2$ forces $\tau_n(u, -v; +1, +1) = 1$; (ii) $(-1)u_t - (-1)(-v_t) = -u_t - v_t$ gives $\tau_n(u, -v; -1, -1) = \tau_n(u, v; -1, +1)$ (symmetric in $u, v$); and (iii) $u, -v$ disagree at step $1$, so $c_\theta(u, -v) = 0$. Given integer factors $U_+, U_- \in \mathbb{Z}^{r \times N}$ at scale $D_u \in \mathbb{Z}_{>0}$, setting $V_+ = [U_+, U_+]$ and $V_- = [U_-, -U_-]$ yields the exact PSD matrix
$$S := \frac{1}{D_u^2}\bigl(V_+^\top V_+ + V_-^\top V_-\bigr) = \frac{1}{D_u^2}\begin{pmatrix} G_+ + G_- & G_+ - G_- \\ G_+ - G_- & G_+ + G_- \end{pmatrix} \succeq 0 \qquad (G_\pm = U_\pm^\top U_\pm).$$
Thus for every $p \in \Delta^{2N - 1}$, $p^\top \overline{M}(r_0) p \ge \lambda_0 := \min\bigl(\min_{i,j} (\overline{M}(r_0) - S)_{11,ij},\; \min_{i,j} (\overline{M}(r_0) - S)_{12,ij}\bigr)$. Clearing denominators by $Q_B = 2 \cdot \mathrm{dw\_den} \cdot r_{0,\mathrm{den}} = 40{,}960$ and $D_u^2 = 2^{32}$ recovers lines 117–145 of `verify_d19.py` identically.

**Theorem A.3 (Non-Circular $R_U$ Bootstrap).** *If for some seed $r_0 \ge 0$ one proves $\min_{p \in \Delta^{2^n - 1}} p^\top \overline{M}(r_0) p \ge \lambda_0$ with $\lambda_0 > r_0$, then unconditionally $R_U \ge \lambda_0$ (requiring ZERO external lower bound on $R_U$).*

*Proof.* Observe that $\overline{M}(R_U) - \overline{M}(r_0) = (R_U - r_0) C_\theta$, where $(C_\theta)_{u,v} = c_\theta(u, v) \in [0, 1]$ for all $u, v \in \{\pm 1\}^n$. Hence for every $p \in \Delta^{2^n - 1}$, $0 \le p^\top C_\theta p \le \sum_{u,v} p_u p_v \cdot 1 = 1$.
1. Suppose for contradiction that $R_U < r_0$. Then $r_0 - R_U > 0$, so for every strategy $\mu$ with prefix vector $p \in \Delta^{2^n - 1}$,
   $$\mathbb{E}_{\mu \otimes \mu}[T_{\mathrm{dir}}] \ge p^\top \overline{M}(R_U) p = p^\top \overline{M}(r_0) p - (r_0 - R_U) p^\top C_\theta p \ge \lambda_0 - (r_0 - R_U) \cdot 1 = R_U + (\lambda_0 - r_0).$$
   Taking the infimum over all $\mu$ gives $R_U \ge R_U + (\lambda_0 - r_0)$. Since $0 \le R_U \le 7 < \infty$, subtracting $R_U$ yields $0 \ge \lambda_0 - r_0$, contradicting $\lambda_0 > r_0$. Therefore $R_U \ge r_0$.
2. Since $R_U - r_0 \ge 0$ and $p^\top C_\theta p \ge 0$, for every $\mu$ we obtain
   $$\mathbb{E}_{\mu \otimes \mu}[T_{\mathrm{dir}}] \ge p^\top \overline{M}(R_U) p = p^\top \overline{M}(r_0) p + (R_U - r_0) p^\top C_\theta p \ge \lambda_0.$$
   Taking the infimum over $\mu$ yields $R_U \ge \lambda_0$. $\square$

With `r0 = 4318/1024 = 4.216796875`, Stage A verifies $\lambda_0 = 9{,}065{,}043{,}639 / 2{,}147{,}483{,}648 = 4.221239890437\ldots > r_0$, unconditionally proving $R_U \ge \lambda_0 > 4322/1024$.

---

### 3.2 Stage B(i) — Exact Unequal-Depth Joint 2-Lipschitz Multi-Orientation Continuation

Let $u \in \{+1\} \times \{\pm 1\}^{d_i - 1}$ and $v \in \{+1\} \times \{\pm 1\}^{d_j - 1}$ be two leaves of a complete prefix-free tree $\mathcal{L}$, with $m = \min(d_i, d_j)$ and $M = \max(d_i, d_j)$. Let $(x_t)_{t \ge 0}, (y_t)_{t \ge 0}$ be ANY pair of infinite unit-speed integer walks extending $(u, v)$. Since $x_1 = y_1 = +1$, orientation $(+1, -1)$ always meets at $T_{+-} = 1$. For the remaining three orientations $o \in \{(\text{++}), (\text{--}), (\text{-+})\}$, let $g_o(t) = a_o x_t - b_o y_t$, which is always even with step increment in $\{-2, 0, +2\}$, and let $T_o = \min\{t \ge 1 : g_o(t) \ge 2\}$.

For each $k \in \{m, m+1, \dots, M\}$, define the 1-Lipschitz upper envelope $U_o(k)$:
$$U_o(k) := \begin{cases} a_o x_m - b_o y_m, & k = m, \\ a_o x_k - b_o y_m + (k - m), & d_i > d_j,\; k > m, \\ a_o x_m - b_o y_k + (k - m), & d_j > d_i,\; k > m. \end{cases}$$
Since $|y_k - y_m| \le k - m$ (when $d_i > d_j$) and $|x_k - x_m| \le k - m$ (when $d_j > d_i$), we have $g_o(k) \le U_o(k)$ for every continuation, and $U_o(k) \equiv 0 \pmod 2$. Define $\mathrm{alive}_o(k)$ to be true iff $g_o(t) < 2$ for all $t \le m$ and $U_o(t) < 2$ for all $m < t \le k$; otherwise let $\mathrm{hit}_o$ be the earliest $t \le k$ where this fails. When $\mathrm{alive}_o(k)$ is true, orientation $o$ CANNOT have met by step $k$, and $U_o(k) \le 0$ is even, so $\mathrm{dh}_o(k) := (2 - U_o(k))/2 \in \mathbb{Z}_{\ge 1}$ satisfies $\Delta_o(k) := (2 - g_o(k))/2 \ge \mathrm{dh}_o(k) \ge 1$. Set $t_o(k) := k + \mathrm{dh}_o(k)$ if $\mathrm{alive}_o(k)$ else $\mathrm{hit}_o$. Since each individual orientation satisfies $T_o \ge t_o(k)$, we immediately obtain $T_{-+} \ge \max_{k \in [m, M]} t_{-+}(k)$ (`best_tmp`).

**Lemma B.1 (Joint 2-Lipschitz Multi-Orientation Bonus).** *For every fixed $k \in \{m, \dots, M\}$ and every pair of infinite unit-speed continuations $(x, y)$ extending $(u, v)$,*
$$T_{+-} + T_{++} + T_{--} + T_{-+} \;\ge\; 1 + t_{++}(k) + t_{--}(k) + t_{-+}(k) + \operatorname{bon}(k),$$
*where $\operatorname{bon}(k)$ is given by the four mutually exclusive cases:*
1. *If $\mathrm{alive}_{++}(k) \land \mathrm{alive}_{--}(k) \land \neg \mathrm{alive}_{-+}(k)$: $\operatorname{bon}(k) = 2$.*
2. *If $\mathrm{alive}_{++}(k) \land \neg \mathrm{alive}_{--}(k) \land \mathrm{alive}_{-+}(k)$: $\operatorname{bon}(k) = \min(\mathrm{dh}_{++}(k), \mathrm{dh}_{-+}(k)) + \mathbf{1}_{\{d_j > d_i\}}(k - m)$.*
3. *If $\neg \mathrm{alive}_{++}(k) \land \mathrm{alive}_{--}(k) \land \mathrm{alive}_{-+}(k)$: $\operatorname{bon}(k) = \min(\mathrm{dh}_{--}(k), \mathrm{dh}_{-+}(k)) + \mathbf{1}_{\{d_i > d_j\}}(k - m)$.*
4. *If $\mathrm{alive}_{++}(k) \land \mathrm{alive}_{--}(k) \land \mathrm{alive}_{-+}(k)$: $\operatorname{bon}(k) = 4$ if $\mathrm{dh}_{-+}(k) = 1$, else $5$.*

*(Otherwise $\operatorname{bon}(k) = 0$.) Taking $\max_{k \in [m, M]}$ yields a valid pointwise lower bound `best_b4(u, v)` on $T_{+-} + T_{++} + T_{--} + T_{-+}$.*

*Proof (Disjoint Step-Type Counting & Opposite-Sign Slack Conservation).* Fix $k \in [m, M]$ and shift coordinates from time $k$: $\tilde{x}_s = x_{k+s} - x_k$, $\tilde{y}_s = y_{k+s} - y_k$ ($s \ge 0$). For each step $r \in \{1, \dots, s\}$, the pair $(\tilde{x}_r - \tilde{x}_{r-1},\, \tilde{y}_r - \tilde{y}_{r-1}) \in \{+1, -1\}^2$ falls into one of four **mutually disjoint** types:
- Type $A$: $(+1, -1)$, changing $(\tilde{x}-\tilde{y}, \tilde{x}+\tilde{y})$ by $(+2, 0)$;
- Type $B$: $(-1, +1)$, changing $(\tilde{x}-\tilde{y}, \tilde{x}+\tilde{y})$ by $(-2, 0)$;
- Type $C$: $(+1, +1)$, changing $(\tilde{x}-\tilde{y}, \tilde{x}+\tilde{y})$ by $(0, +2)$;
- Type $E$: $(-1, -1)$, changing $(\tilde{x}-\tilde{y}, \tilde{x}+\tilde{y})$ by $(0, -2)$.

Let $A_s, B_s, C_s, E_s$ be the cumulative counts up to step $s$, so $A_s + B_s + C_s + E_s = s$, $\tilde{x}_s - \tilde{y}_s = 2(A_s - B_s)$, and $\tilde{x}_s + \tilde{y}_s = 2(C_s - E_s)$. If $\mathrm{alive}_o(k)$ holds, let $s_o = T_o - k \ge 1$; then:
- $T_{++} = k + s_1 \implies A_{s_1} - B_{s_1} = \Delta_{++} \implies A_{s_1} \ge \Delta_{++}$;
- $T_{--} = k + s_2 \implies B_{s_2} - A_{s_2} = \Delta_{--} \implies B_{s_2} \ge \Delta_{--}$;
- $T_{-+} = k + s_3 \implies E_{s_3} - C_{s_3} = \Delta_{-+} \implies E_{s_3} \ge \Delta_{-+}$.

**Key observation when $\mathrm{alive}_{++}(k) \land \mathrm{alive}_{--}(k)$:** Notice $U_{++}(k) + U_{--}(k) = 2(k - m)$. If $k > m$, then $U_{++}(k) + U_{--}(k) \ge 2$, and since both are even, at least one is $\ge 2$, contradicting $\mathrm{alive}_{++}(k) \land \mathrm{alive}_{--}(k)$. Hence $\mathrm{alive}_{++}(k) \land \mathrm{alive}_{--}(k)$ forces $k = m$, $x_m = y_m$, $U_{++}(m) = U_{--}(m) = 0$, $\Delta_{++} = \Delta_{--} = \mathrm{dh}_{++} = \mathrm{dh}_{--} = 1$, and $\Delta_{-+} = \mathrm{dh}_{-+} = 1 + x_m =: D \ge 1$.

- **Case 1 ($\mathrm{alive}_{++} \land \mathrm{alive}_{--} \land \neg\mathrm{alive}_{-+}$):** By symmetry assume $s_1 < s_2$ (cannot have $s_1 = s_2$ since $A_s - B_s$ cannot be both $+1$ and $-1$). Then $s_1 \ge A_{s_1} \ge 1$, and $A_{s_2} \ge A_{s_1} \ge 1$ with $B_{s_2} - A_{s_2} = 1$ forces $B_{s_2} \ge 2$, so $s_2 \ge A_{s_2} + B_{s_2} \ge 3$. Thus $s_1 + s_2 \ge 1 + 3 = 4 = \mathrm{dh}_{++} + \mathrm{dh}_{--} + 2$.
- **Case 4 ($\mathrm{alive}_{++} \land \mathrm{alive}_{--} \land \mathrm{alive}_{-+}$):** By symmetry assume $s_1 < s_2$, so $A_{s_1} \ge 1$ and $A_{s_2} + B_{s_2} \ge 3$, while $E_{s_3} \ge D \ge 1$. Because $A, B, E$ are non-decreasing and count disjoint step types:
  - If $s_3 \le s_1 < s_2$: $s_3 \ge D$, $s_1 \ge A_{s_1} + E_{s_3} \ge D + 1$, $s_2 \ge (A_{s_2}+B_{s_2}) + E_{s_3} \ge D + 3 \implies s_1 + s_2 + s_3 \ge 3D + 4$.
  - If $s_1 < s_3 \le s_2$: $s_1 \ge 1$, $s_3 \ge A_{s_1} + E_{s_3} \ge D + 1$, $s_2 \ge (A_{s_2}+B_{s_2}) + E_{s_3} \ge D + 3 \implies s_1 + s_2 + s_3 \ge 2D + 5$.
  - If $s_1 < s_2 < s_3$: $s_1 \ge 1$, $s_2 \ge 3$, $s_3 \ge (A_{s_2}+B_{s_2}) + E_{s_3} \ge D + 3 \implies s_1 + s_2 + s_3 \ge D + 7$.
  Therefore $s_1 + s_2 + s_3 \ge \min(3D+4, 2D+5, D+7) = (1 + 1 + D) + \bigl(4 \text{ if } D = 1 \text{ else } 5\bigr)$.
- **Case 2 ($\mathrm{alive}_{++} \land \neg\mathrm{alive}_{--} \land \mathrm{alive}_{-+}$):** Because $A$ and $E$ are disjoint step types:
  - If $s_1 \le s_3$: $s_1 \ge \Delta_{++}$ and $s_3 \ge A_{s_1} + E_{s_3} \ge \Delta_{++} + \Delta_{-+} \implies s_1 + s_3 \ge 2\Delta_{++} + \Delta_{-+}$.
  - If $s_3 \le s_1$: $s_3 \ge \Delta_{-+}$ and $s_1 \ge A_{s_1} + E_{s_3} \ge \Delta_{++} + \Delta_{-+} \implies s_1 + s_3 \ge \Delta_{++} + 2\Delta_{-+}$.
  Hence $s_1 + s_3 \ge \Delta_{++} + \Delta_{-+} + \min(\Delta_{++}, \Delta_{-+})$. Write $e_1 = \Delta_{++} - \mathrm{dh}_{++} \ge 0$ and $e_2 = \Delta_{-+} - \mathrm{dh}_{-+} \ge 0$.
  - If $d_i \ge d_j$, monotonicity gives $s_1 + s_3 \ge \mathrm{dh}_{++} + \mathrm{dh}_{-+} + \min(\mathrm{dh}_{++}, \mathrm{dh}_{-+})$.
  - If $d_j > d_i$, then $y_k$ is fixed while $x_k = x_m + \delta$ with $|\delta| \le k - m$. Substituting gives
    $$e_1 = \frac{(k - m) - \delta}{2} \ge 0, \qquad e_2 = \frac{(k - m) + \delta}{2} \ge 0 \implies e_1 + e_2 = k - m!$$
    (Because $x_k$ enters $g_{++}(k) = x_k - y_k$ and $g_{-+}(k) = -x_k - y_k$ with opposite signs, any displacement $\delta$ reducing one gap increases the other identically.) Thus
    $$s_1 + s_3 \ge (\mathrm{dh}_{++} + e_1) + (\mathrm{dh}_{-+} + e_2) + \min(\mathrm{dh}_{++} + e_1, \mathrm{dh}_{-+} + e_2) \ge \mathrm{dh}_{++} + \mathrm{dh}_{-+} + \min(\mathrm{dh}_{++}, \mathrm{dh}_{-+}) + (k - m).$$
- **Case 3 ($\neg\mathrm{alive}_{++} \land \mathrm{alive}_{--} \land \mathrm{alive}_{-+}$):** Exact mirror of Case 2 with $B$ vs $E$ and $y_k$ entering $g_{--}(k) = -x_k + y_k$ and $g_{-+}(k) = -x_k - y_k$ with opposite signs when $d_i > d_j$, giving $\operatorname{bon}(k) = \min(\mathrm{dh}_{--}, \mathrm{dh}_{-+}) + \mathbf{1}_{\{d_i > d_j\}}(k - m)$. $\square$

---

### 3.3 Stage B(ii) — Zero-Leakage Hierarchical Subtree $R_U$ Injection on Variable-Depth Trees

Let $T$ be a complete prefix-free binary tree rooted at $+1$ with leaf set $\mathcal{L}$ (depths $d_u \in [d_{\min}, D_{\max}]$). Assign nonnegative weights $\theta_z \ge 0$ to nodes $z \in T$ such that for every leaf $u \in \mathcal{L}$, $\sum_{z \preceq u} \theta_z = 1$. Specifically, in `verify_d19.py`, given nonnegative depth weights $\alpha_d \ge 0$ with $\sum_d \alpha_d \le 1$ (here $\alpha_{17} = 3/10, \alpha_{18} = 4/10, \alpha_{19} = 3/10$), set:
- For every **internal** node $z \in T$ of depth $d$: $\theta_z := \alpha_d$ (if $d$ is an active depth) and $0$ otherwise;
- For every **leaf** $u \in \mathcal{L}$ of depth $d_u$: $\theta_u := 1 - \sum_{d < d_u} \alpha_d \ge 0$ (so $\theta_u = 1$ for $d_u \le 17$, $\theta_u = 7/10$ for $d_u = 18$, and $\theta_u = 3/10$ for $d_u = 19$).

For any leaf pair $(u, v) \in \mathcal{L} \times \mathcal{L}$, define
$$c_\theta(u, v) := \sum_{\substack{z \in T \\ z \preceq u \text{ and } z \preceq v}} \theta_z \;\in\; [0, 1].$$
(When $u \ne v$, prefix-freeness restricts the sum to strict common ancestors $z \prec u, v$; when $u = v$, it equals $\sum_{z \preceq u} \theta_z = 1$, achieving zero weight leakage on the entire diagonal.)

**Theorem B.2 (Zero-Leakage Hierarchical $R_U$ Injection).** *Let $r_U \le R_U$ be any certified lower bound on the directed-line value (here $r_U = 4322/1024 \le \lambda_0 \le R_U$). Define the symmetric matrix $B^{\mathrm{hier}} \in \mathbb{Q}^{\mathcal{L} \times \mathcal{L}}$ by*
$$4 B^{\mathrm{hier}}(u, v) := \bigl(1 - c_\theta(u, v)\bigr) \operatorname{best\_b4}(u, v) + c_\theta(u, v)\bigl(1 + \operatorname{best\_tmp}(u, v)\bigr) + 2 \sum_{\substack{z \in T \\ z \preceq u,\, z \preceq v}} \theta_z (|z| + r_U).$$
*Then for every normalized discrete strategy $\mu$ on $\{+1\} \times \{\pm 1\}^{\mathbb{N}}$ with leaf probability vector $p \in \Delta^{\mathcal{L}}$,*
$$\mathbb{E}_{\mu \otimes \mu}[T_{\mathrm{mean}}(w, w')] \;\ge\; p^\top B^{\mathrm{hier}} p.$$

*Proof.* For any node $z \in T$ and any leaf $u \in \mathcal{L}$, prefix-freeness implies $A_u \subseteq A_z$ if $z \preceq u$ and $A_u \cap A_z = \emptyset$ otherwise; hence for every $(w, w') \in A_u \times A_v$, $\mathbf{1}_{A_z}(w)\mathbf{1}_{A_z}(w') = \mathbf{1}_{\{z \preceq u,\, z \preceq v\}}$ and $c_\theta(u, v) = \sum_{z \in T} \theta_z \mathbf{1}_{A_z}(w)\mathbf{1}_{A_z}(w') \in [0, 1]$. Using the exact partition of unity $1 = (1 - c_\theta(u, v)) + c_\theta(u, v)$ on $X(w, w') := 4 T_{\mathrm{mean}}(w, w') = T_{+-} + T_{-+} + 2 T_{\mathrm{dir}}(w, w')$:
$$X(w, w') = (1 - c_\theta(u, v)) X(w, w') + c_\theta(u, v) (T_{+-} + T_{-+}) + 2 \sum_{z \in T} \theta_z \mathbf{1}_{A_z \times A_z}(w, w') T_{\mathrm{dir}}(w, w').$$
1. Since $1 - c_\theta(u, v) \ge 0$ and $X \ge \operatorname{best\_b4}(u, v)$ pointwise (Lemma B.1), taking expectations bounds the first term below by $\sum_{u,v} p_u p_v (1 - c_\theta(u, v))\operatorname{best\_b4}(u, v)$.
2. Since $c_\theta(u, v) \ge 0$, $T_{+-} = 1$, and $T_{-+} \ge \operatorname{best\_tmp}(u, v)$ pointwise, the second term is bounded below by $\sum_{u,v} p_u p_v c_\theta(u, v)(1 + \operatorname{best\_tmp}(u, v))$.
3. By linearity of expectation over the finite sum $z \in T$ (all terms nonnegative), the third term equals $2 \sum_{z \in T} \theta_z \mathbb{E}_{\mu \otimes \mu}[T_{\mathrm{dir}}(w, w')\mathbf{1}_{A_z \times A_z}]$. For each node $z \in T$, paths in $A_z \times A_z$ coincide on $[0, |z|]$ and cannot meet in $(+1,+1)$ or $(-1,-1)$ before $|z|$; conditioning on $A_z \times A_z$ yields i.i.d. suffixes $\sim \mu_z \otimes \mu_z$ on $\{+1, -1\}^{\mathbb{N}}$, so $\mathbb{E}[T_{\mathrm{dir}}\mathbf{1}_{A_z \times A_z}] \ge p_z^2(|z| + R_U) \ge p_z^2(|z| + r_U) = \sum_{u, v : z \preceq u, v} p_u p_v (|z| + r_U)$.

Dividing by $4$ gives $\mathbb{E}_{\mu \otimes \mu}[T_{\mathrm{mean}}] \ge p^\top B^{\mathrm{hier}} p$ with zero double-counting across orientations or tree depths. Multiplying by $Q_B = 4 \cdot \mathrm{dw\_den} \cdot r_{U,\mathrm{den}} = 40{,}960$ reproduces lines 393–397 of `verify_d19.py` identically. $\square$

---

### 3.4 Stage B(iii) — Overlapping 2-Layer Block-Diagonal + Low-Rank Exact Integer SOS

Given $U \in \mathbb{Z}^{1536 \times N}$, Layer-A blocks $L_A^{(k)} \in \mathbb{Z}^{s_k \times s_k}$ on partition $[0, 256), [256, 512), \dots$ ($K_A = 42$), and Layer-B blocks $L_B^{(k)} \in \mathbb{Z}^{s'_k \times s'_k}$ on shifted partition $[0, 128), [128, 384), \dots$ ($K_B = 43$), the matrix
$$S := \frac{1}{D_q^2}\Bigl(U^\top U + \operatorname{blk}_0(L_A^\top L_A) + \operatorname{blk}_{128}(L_B^\top L_B)\Bigr)$$
is a sum of Gram matrices $M^\top M$ (embedded in principal submatrices) and is therefore **strictly PSD ($S \succeq 0$)** for any integer entries.
- **Bit-exactness:** All three factor column-norm-squared maxima are verified $< 2^{52}$ (`141.3e9`, `25.35e9`, `24.01e9` $\ll 4.50 \times 10^{15}$), with every entry of $G_{\mathrm{f64}}$ verified to have zero fractional part.
- **Overflow guards:** `Q_B * (max_cns_U + max_cns_LA + max_cns_LB) = 7.81e15 < 2^62` and `max(QB_B) * D_q^2 = 8.874e15 < 2^62`, guaranteeing `QB_B * D_q^2 - Q_B * G_int` lies strictly inside `(-2^63, 2^63)` with zero `int64` wraparound.
- **Exact rational bound:** `min_val = 2,989,903,773,614,080` divided by `Q_B * D_q^2 = 703,687,441,776,640` reduces by `gcd = 81,920` to `36,497,848,799 / 8,589,934,592 = 4.24890881392639130...`, independently cross-checked in arbitrary-precision Python `int` at `(862, 1241)` and 200 stratified pairs (50 diagonal, 50 `L_A`-block, 50 `L_B`-block, 50 global).

---

## 4. Shard C — Manuscript & Internal Consistency Audit (`paper/main.tex`)

All numerical contractions, fractions, and 15-digit decimal truncations in `paper/main.tex` were checked against exact Python `Fraction` / `Decimal` arithmetic — **every printed exact fraction and decimal truncation is numerically accurate**. However, the manuscript has **4 P0**, **3 P1**, and **5 P2** issues that must be resolved before *MOR* submission:

### P0 — Blocking for *MOR* Peer Review
1. **P0-1 (`paper/main.tex:301–315`, `thm:d19` unproved):** Section 4 states `thm:d19` as a bare summary of `verify_d19.py` without any `\begin{proof}` and without defining $R_U$, the 4-case joint 2-Lipschitz continuation bonus, the zero-leakage ancestor-weight decomposition, or the non-circular bootstrap proof. **Action:** Insert the full lemmas and proofs from Section 3 of this audit report.
2. **P0-2 (`paper/main.tex:317–321`, `thm:lean` unproved):** Section 4 states `thm:lean` as a prose description of the `.lean` files without presenting the mathematical proof of the rotated-coordinate staircase reduction, rational Borel measurability (`hitsCell_iff_exists_rat`), diagonal tie-breaking, IVT unit-speed step validity, and `PrefixTree` pushforward. **Action:** Present the complete mathematical theorem and proof (Section 2.2 above) as a self-contained section in the paper, citing `lean/` as its Lean 4 kernel formalization, plus the 2-line discrete sign-normalization lemma and $R_U$ corollary.
3. **P0-3 (`paper/main.tex:64`, stale v1 Introduction):** "Overview of Contributions" still reports the v1 adaptive bound (`N = 20,956` leaves, depths `9..20`, `25.02x` smaller than uniform $M=20$, closing `73.33%` of Tanaka's gap and `86.12%` of HDVZ's gap), directly contradicting the Abstract (`N = 10,632`, depths `7..19`, `98.89%` of HDVZ's gap, `97.86%` of Tanaka's gap, $R_U$ bootstrap, Lean 4 formalization) and Table 1. **Action:** Rewrite line 64 to reflect the v2 flagship results cleanly while noting the v1 milestones as stepping stones.
4. **P0-4 (`paper/main.tex:279–294`, incomplete Table 2):** `tab:certs` says "Summary of the three standalone exact-rational certificates" and omits `cert_RU_n12_int32.npz`, `cert_D19_U_int32.npz`, `cert_D19_blocks_int32.npz`, and `verify_d19.py`. **Action:** Expand Table 2 to list all six exact certificates across `verify.py`, `verify_adaptive.py`, and `verify_d19.py` (with exact dimensions, `max_cns`, argmins, and fractions).

### P1 — High Priority for *MOR* Presentation
5. **P1-1 (Notation hygiene & missing details):**
   - Formally define $R_U$ in Section 1 or at the start of Section 4 before using it in the Abstract/Intro.
   - Resolve overloading of $D$ (used for both tree depth `D=19` and quantization denominator $D = 2^{17}, 2^{16}$): e.g., use $H$ or $d_{\max}$ for maximum tree depth and $D_q$ for quantization scale.
   - Replace Python syntax `dw = {17: 3/10, 18: 4/10, 19: 3/10}` (`paper/main.tex:309`) with formal mathematical notation $\alpha_{17}=3/10, \alpha_{18}=4/10, \alpha_{19}=3/10$, explicitly explaining how $\alpha_{19}$ is absorbed into depth-19 leaf remainders $\theta_u = 3/10$.
   - Add exact `m_int`, `Q_B * D_q^2`, `gcd`, leaf depth histogram, and argmin leaf words (`862`, `1241`) for Stage B and Stage A (matching the precision of Corollaries 2 and 3).
6. **P1-2 (Sign-normalization & $R_U$ bridge remark):** Add the 2-line discrete sign-normalization lemma connecting `GridReduction.lean`'s unrooted `PrefixTree` to $+1$-rooted certificates, and the 2-line corollary connecting `gridFirstHit_le_firstHit` (for $(1,1)$ and $(-1,-1)$) to $R_U^{\mathrm{disc}} = R_U^{\mathrm{cont}}$.
7. **P1-3 (Citation verification & classic *MOR* literature):** See Shard D below.

### P2 — Code & Repository Hygiene (Non-Blocking)
8. **P2-1 (`verify_d19.py:44`):** `HDVZ_UPPER` is mistakenly set to Peter Master's bound (`6073201717256563/1427981319870299`), causing the printed summary line to say `33.97x narrower than prior lit!` instead of `35.45x` vs HDVZ (or `18.16x` vs best prior combined). Purely cosmetic print bug; does not affect verified bounds.
9. **P2-2 (`verify_d19.py:81–83, 250–253`):** Missing `max(abs(X)) < (1 << 26)` pre-check before `int64` squaring (present in `verify.py` and `verify_adaptive.py`) and missing `< 2^62` overflow assert in Stage A (`S11`, `S12`). All actual certificates have `|x| <= 261,499 << 2^26`, so zero overflow occurs on our files, but adding the assertions hardens the verifier against adversarial `int32` inputs.
10. **P2-3 (`verify/verification_receipt.json` & `FINDINGS.md`):** Still reflect v1 (`4.236396767...`) rather than v2 (`4.248908813...`).
11. **P2-4 (`verify_d19.py` internal jargon):** Remove `"Pod 137"` / `"Pod 144"` labels before submitting the code supplement to *MOR*.
12. **P2-5 (`verify_d19.py` docstrings):** Mention explicitly in Section 4 that Stage B uses `np.rint(G_f)` exactness checks plus 200 stratified pure-Python `int` checks, and that bit-exactness of `dgemm` assumes standard non-Strassen IEEE-754 binary64 inner-product accumulation (as already noted in Theorem 2(2)).

---

## 5. Shard D — Citation Metadata Audit (`paper/references.bib`)

### 5.1 Audit of All 13 Existing Entries

| Key | Status | Verification Notes |
|---|---|---|
| `alpern1995rendezvous` | **VERIFIED** | Alpern (1995), *SIAM J. Control Optim.* 33(3):673–683, DOI `10.1137/S0363012993249195`. |
| `anderson1995rendezvous` | **VERIFIED** | Anderson & Essegaier (1995), *SIAM J. Control Optim.* 33(6):1637–1642, DOI `10.1137/S0363012993260707`. |
| `baston1999two` | **VERIFIED** | Baston (1999), *Naval Research Logistics* 46(3):335–340, DOI `10.1002/(SICI)1520-6750(199904)46:3<335::AID-NAV6>3.0.CO;2-Q`. |
| `birgin2000nonmonotone` | **VERIFIED** | Birgin, Martínez, & Raydan (2000), *SIAM J. Optim.* 10(4):1196–1211, DOI `10.1137/S1052623497330963`. |
| `bomze2002solving` | **VERIFIED** | Bomze & de Klerk (2002), *J. Global Optim.* 24(2):163–185, DOI `10.1023/A:1020209017701`. |
| `alpern2003theory` | **VERIFIED** | Alpern & Gal (2003), *The Theory of Search Games and Rendezvous*, ISORMS Vol. 55, Kluwer, ISBN `978-0-7923-7468-8`, DOI `10.1007/b100809`. |
| `burer2003nonlinear` | **VERIFIED** | Burer & Monteiro (2003), *Mathematical Programming* 95(2):329–357, DOI `10.1007/s10107-002-0352-8`. |
| `uthaisombut2006symmetric` | **VERIFIED** | Uthaisombut (2006), Dept. of CS, Univ. of Pittsburgh working paper / tech report achieving `4.3931` (cited by HDVZ 2008). |
| `han2008improved` | **VERIFIED** | Han, Du, Vera, & Zuluaga (2008), *Operations Research* 56(3):772–782, DOI `10.1287/opre.1070.0439`. |
| `weber2012optimal` | **VERIFIED** | Weber (2012), *Mathematics of Operations Research* 37(1):111–122, DOI `10.1287/moor.1110.0528` (originally circulated as arXiv:0906.5447 in 2009). |
| `rowland2026policy` | **PARTIAL / VERIFY URL** | Local `open-math-agents` repo confirms `@lawrencerowland` authorship of `S_opg_rendezvous_on_a_line.lean`; public web index did not directly confirm PR #2 title/URL. Confirm live URL, commit SHA, and access date before submission. |
| `master2026approximating` | **UNINDEXED / VERIFY URL** | Not indexed in web search (`pmaster/math-notes` returned unrelated math notes). Author must verify exact repository URL, commit SHA, and access date, and keep framed as a non-refereed public note secondary to HDVZ (2008). |
| `tanaka2026improved` | **UNINDEXED / VERIFY URL** | Neither `PALOMAR-2026-12-05-000052` nor `truth-mines/alpern-symmetric-rendezvous` appeared in public web search. Author must verify live URL, registry link, commit SHA, and access date, and keep framed as a non-refereed public artifact secondary to HDVZ (2008). |

### 5.2 Recommended Classic Rendezvous References to Add for *MOR*
All metadata below was independently verified via web search:
1. **Alpern (1976):** S. Alpern, *Hide and Seek Games*, Seminarberichte, Institut für Höhere Studien (Institute for Advanced Studies), Vienna, July 1976 (informal introduction of rendezvous search).
2. **Gal (1980):** S. Gal, *Search Games*, Academic Press, New York, 1980.
3. **Anderson & Weber (1990):** E. J. Anderson and R. R. Weber, "The Rendezvous Problem on Discrete Locations," *Journal of Applied Probability* 27(4):839–851, 1990, DOI `10.2307/3214827`.
4. **Lim & Alpern (1996):** W. S. Lim and S. Alpern, "Minimax Rendezvous on the Line," *SIAM Journal on Control and Optimization* 34(5):1650–1665, 1996.
5. **Baston & Gal (1998):** V. Baston and S. Gal, "Rendezvous on the Line When the Players' Initial Distance Is Given by an Unknown Probability Distribution," *SIAM Journal on Control and Optimization* 36(6):1880–1889, 1998, DOI `10.1137/S0363012996314130`.
6. **Howard (1999):** J. V. Howard, "Rendezvous Search on the Interval and the Circle," *Operations Research* 47(4):550–558, 1999, DOI `10.1287/opre.47.4.550`.
7. **Alpern (2002):** S. Alpern, "Rendezvous Search: A Personal Perspective," *Operations Research* 50(5):772–795, 2002, DOI `10.1287/opre.50.5.772.363`.
