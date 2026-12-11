# Manuscript QA Signoff Report — DOI-33 (MOR Manuscript)

- **Target Manuscript:** `/home/jrob1/projects/symmetric-rendezvous-line-bounds/paper/main.tex` & `main.pdf` (`18` pages, US Letter)
- **Baseline Audit:** `/home/jrob1/projects/symmetric-rendezvous-line-bounds/audit/BLIND_CRITIC_AUDIT.md`
- **QA Date:** 2026-12-11
- **Reviewer Role:** Academic Exposition Studio Dual-Critic QA Referee (read-only over manuscript & code)
- **Verdict:** **`NEEDS_FIX`** (`0` P0 blockers — all 4 prior P0s from `BLIND_CRITIC_AUDIT.md` are **CLOSED**; `1` P1 missing symmetric case in the proof of Theorem 2.2(2); `3` P2 minor polish items)

---

## 1. Check Summary

| QA Dimension | Status | Notes |
|---|---|---|
| **Rule 6 Prose & Voice Hygiene** | **PASS** | `0` stray `!` in prose; `0` banned cheerleading words; `0` internal workflow jargon (`DOI-33`, `Pod 137`, `Pod 144`, etc.); `0` unresolved `??` or `[?]` in `pdftotext`; `0` LaTeX log warnings or overfull boxes. |
| **Prior Audit Closure (`BLIND_CRITIC_AUDIT.md` P0/P1)** | **CLOSED** | All 4 P0 items and P1-1/P1-2/P1-3 closed: `thm:grid_reduction`, `cor:sign_and_RU`, `prop:ru_recursion`, `lem:ru_sigma`, `thm:ru_bootstrap`, `cor:ru_exact`, `lem:joint_2lip`, `thm:hier_ru`, `thm:overlapping_sos`, and `cor:d19_exact` all have full, rigorous proofs; Intro updated to v2 flagship results; Table 2 lists all 6 standalone certificates; $R_U$ defined in Eq. (1.2) before use; $D$ overloading resolved via $H$ (max tree depth), $\mathcal{D}$ (active depth set), and $D_q / D_u$ (quantization scales); Python dict syntax replaced with formal $\alpha_d, \theta_u$ notation; all 7 classic *MOR* references + `demoura2021lean4` added and cited. |
| **New Proof Rigor & Arithmetic Check** | **NEEDS_FIX (1 P1)** | Every fraction, decimal truncation, width contraction ($35.45\times$, $18.67\times$, $18.16\times$, $6.91\times$, $5.21\times$), lower-gap closure ($98.89\%$, $97.86\%$), leaf depth histogram ($\sum = 10{,}632$, Kraft $= 2^{18}$), overflow bound ($7.812 \times 10^{15} < 2^{62}$), and argmin word length independently verified in Python (`0` discrepancies). All proofs in Sections 3–5 verified line by line (`0` algebraic errors). **One P1 omission found in `thm:grid_reduction`(2)** (`main.tex:196`): the proof asserts only one non-trivial branch for `gridU(s,k) <= gridU(s,k+1) <= gridU(s,k) + 1`, skipping the symmetric branch `gridU(s,k) = i_k` with `i_{k+1} = i_k + 1` (ruling out `gridU(s,k+1) = i_k + 2`). |
| **Visual PDF Spot-Check (`pp. 1, 3, 4, 15, 16`)** | **PASS** | All five inspected pages (including Table 1 on p. 4 and Table 2 on p. 16) have zero clipped text, zero overlapping tables, clean displayed equations, and publication-grade typography. One minor P2 math-italic nit (`\|col\|_2^2`) in Table 2. |

---

## 2. Findings

### P0 — Blocking Defects
*None.* All four P0 items from `BLIND_CRITIC_AUDIT.md` (proving `thm:d19` / Section 5, proving `thm:lean` / Section 2, updating the stale v1 Introduction, and expanding Table 2 to all six certificates) are completely closed.

### P1 — Required Fix Before MOR Submission
1. **P1-1 (Omitted second non-trivial branch in proof of Theorem 2.2(2) — `paper/main.tex:196`, PDF p. 5):**
   - **Defect:** To prove $\operatorname{gridU}(s, k) \le \operatorname{gridU}(s, k+1) \le \operatorname{gridU}(s, k) + 1$ given $i_{k+1} \in \{i_k, i_k + 1\}$, line 196 writes: *"the only non-trivial case for $\operatorname{gridU}(s, k) \le \operatorname{gridU}(s, k+1) \le \operatorname{gridU}(s, k) + 1$ occurs when $\neg\operatorname{hitsCell}(s, i_k, k - i_k)$ (so $\operatorname{gridU}(s, k) = i_k + 1$) and $i_{k+1} = i_k$."*
   - **Why incomplete:** Out of the four combinations of $(\operatorname{gridU}(s, k) \in \{i_k, i_k+1\}) \times (i_{k+1} \in \{i_k, i_k+1\})$, two are immediate, one is the IVT branch proved on line 196, and the **fourth branch** — $\operatorname{hitsCell}(s, i_k, k - i_k)$ (so $\operatorname{gridU}(s, k) = i_k$) together with $i_{k+1} = i_k + 1$ — requires ruling out $\operatorname{gridU}(s, k+1) = i_{k+1} + 1 = i_k + 2$, i.e., proving $\operatorname{hitsCell}(s, i_k + 1, k - i_k)$.
   - **Fix (2-sentence completion):** Note that if $\operatorname{hitsCell}(s, i_k, k - i_k)$ holds at some $t_0$ and $i_{k+1} = i_k + 1$, then $u_s(t_0) < i_k + 1 \le u_s(k+1)$ forces $t_0 < k+1$ by monotonicity of $u_s$; hence $k - i_k \le v_s(t_0) \le v_s(k+1) = (k+1) - u_s(k+1) \le k - i_k$, giving $u_s(k+1) = i_k + 1$ and $v_s(k+1) = k - i_k$, so $t = k+1$ itself witnesses $\operatorname{hitsCell}(s, i_k + 1, k - i_k)$ and $\operatorname{gridU}(s, k+1) = i_k + 1 = \operatorname{gridU}(s, k) + 1$.

### P2 — Minor Polish & Pre-Submission Hygiene (Optional)
1. **P2-1 (Math italics for `col` in Table 2 — `paper/main.tex:596–597`, PDF p. 16):** Rows 4 and 5 write `$\max\|col\|_2^2$`, which typesets `col` as italic variables ($c \cdot o \cdot l$). Replace with `$\max\|\mathrm{col}\|_2^2$`.
2. **P2-2 (Standing URL/SHA check on three unrefereed 2026 citations — `paper/references.bib:196–219`):** `rowland2026policy`, `master2026approximating`, and `tanaka2026improved` are properly framed as unrefereed public benchmarks in the prose, Table 1, and bibliography; verify exact live URLs, commit SHAs, and access dates before *MOR* submission.
3. **P2-3 (Minor structural polish):** `cor:sign_and_RU` (`main.tex:216–222`) embeds its short proofs inline in the corollary statement rather than in a `\begin{proof}` block; `prop:ru_recursion` (`main.tex:364`) uses $\tau_n(u, v; \pm 1, \pm 1)$ for arbitrary $\pm 1$-rooted words (an immediate extension of Lemma 4.1's formula from $+1$-rooted trees). Neither affects mathematical validity.

---

## 3. Signoff Gate
Once **P1-1** (adding the 2-sentence symmetric branch in the proof of Theorem 2.2(2)) is patched and `main.pdf` is rebuilt, the *MOR* manuscript is ready for **`PASS`** signoff.

---

## Post-Fix Verification Addendum (`2026-12-10`)

- **P1-1 (Symmetric Branch B in `thm:grid_reduction`(2)):** Resolved by explicitly splitting the step-validity proof into Branch A (`¬hitsCell(s, i_k, k - i_k)` with `i_{k+1} = i_k` via IVT) and Branch B (`hitsCell(s, i_k, k - i_k)` with `i_{k+1} = i_k + 1`, proving `u_s(k+1) = i_k + 1` and `v_s(k+1) = k - i_k`).
- **P2-1 (Table 2 typography):** Replaced `\|col\|_2^2` with `\|\mathrm{col}\|_2^2` in Table 2.
- **Final Rebuild:** `latexmk -pdf` exited `0`, `18` pages, `0` errors, `0` warnings, `0` overfull `\hbox`es.
- **Updated Verdict:** **`PASS`** (`0` P0, `0` P1).
