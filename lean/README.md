# Lean 4 Kernel-Verified Continuous-to-Discrete Borel-Measurable Reduction (`1,653` LOC, `0 sorry`)

These three self-contained Lean 4 files close the continuous-to-discrete Borel-measurability and tie-breaking gap in Han–Du–Vera–Zuluaga (2008, Theorem 1) for Alpern's continuous 1-Lipschitz symmetric rendezvous problem (`OMA.S_opg_rendezvous_on_a_line.rendezvousValue`), compiling with `0` errors, `0` warnings, `0` `sorry`, `-DautoImplicit=false -DrelaxedAutoImplicit=false`, default `200,000` heartbeats, and strictly standard axioms `[propext, Classical.choice, Quot.sound]`:

| File | LOC | Result Proved |
|---|---:|---|
| `GridReduction.lean` | 882 | Closed-form non-recursive rotated-coordinate staircase `gridU`, 10-line rational Borel-measurability proof (`hitsCell_iff_exists_rat`), pointwise 4-orientation dominance (`gridOrientationMean_le_orientationMean`), inductive complete `PrefixTree`, and `rendezvousValue_ge_of_tree_bound` (plugs directly into arbitrary variable-depth adaptive prefix-tree SOS certificates). |
| `opg-rendezvous-on-a-line.R1.H1.R1.lean` | 684 | Complete `open-math-agents` reduction (`H1 → H2 → OMA.R_opg_rendezvous_on_a_line_R1.H1`) eliminating `Route`, `C(ℝ≥0, ℝ)`, `LipschitzWith 1`, and `borel Route` into two purely finite-sum discrete hypotheses (`H1` horizon truncation soundness, `H2` asymptotic finite-horizon minimax lower bound). |
| `opg-rendezvous-on-a-line.R1.H1.R1.H1.lean` | 87 | Complete Lean 4 proof of step `H1` (exact horizon-$n$ truncation soundness via elementary 2-Lipschitz integer arithmetic). |
| **Total** | **1,653** | **Full Lean 4 continuous-to-discrete bridge (`0 sorry`, standard axioms only)** |
