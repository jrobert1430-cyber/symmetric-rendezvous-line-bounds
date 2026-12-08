import OMAStatements.S_opg_rendezvous_on_a_line
import Mathlib

/-!
# Continuous-to-Discrete Borel-Measurable Rotated-Coordinate Staircase Reduction

Formalizes Theorem 1 (Deterministic Borel-Measurable Grid Reduction) for Alpern's
symmetric rendezvous problem on a line (`OMA.S_opg_rendezvous_on_a_line`), together
with the Discrete Prefix-Tree Pushforward Lemma.

## Main Results
1. **Rotated coordinates** `rotU s t = (t + s t)/2`, `rotV s t = (t - s t)/2`:
   zero at `0`, continuous, monotone non-decreasing, 1-Lipschitz, `rotU + rotV = t`,
   `rotU - rotV = s t`.
2. **Closed-form deterministic staircase** `gridU s k` and unit-speed grid path
   `gridStep s k = 2 * gridU s k - k`:
   - `gridU s 0 = 0`, `gridU s k ≤ k`, `gridU s k ≤ gridU s (k + 1) ≤ gridU s k + 1`.
   - Every lattice cell `(⌊rotU s t⌋₊, ⌊rotV s t⌋₊)` visited by `(rotU s, rotV s)`
     satisfies `gridU s (i + j) = i` (`gridU_eq_of_hitsCell`).
   - **Borel measurability** (`measurable_gridU`, `measurable_gridStep`, `measurable_gridBits`)
     via the exact rational characterization of `hitsCell`.
3. **Pointwise dominance in all 4 orientations** (`gridFirstHit_le_firstHit`,
   `gridOrientationMean_le_orientationMean`):
   for all `f g : Route` and `a, b ∈ {1, -1}`,
   `gridFirstHit a b (gridStep f) (gridStep g) ≤ firstHit a b f g`,
   hence `gridOrientationMean (gridStep f) (gridStep g) ≤ orientationMean f g`.
4. **Discrete Prefix-Tree Pushforward Lemma** (`expectedTime_ge_tree_sum`,
   `rendezvousValue_ge_of_tree_bound`, `rendezvousValue_ge_of_prefix_bound`):
   reduces lower bounds on `rendezvousValue` unconditionally to quadratic-form lower
   bounds over any complete prefix-free binary tree `PrefixTree` or uniform horizon `Fin n → Bool`.
-/

open MeasureTheory
open scoped ENNReal NNReal

namespace OMA.RendezvousGridReduction

open OMA.S_opg_rendezvous_on_a_line

local instance : MeasurableSpace Route := borel Route
local instance : BorelSpace Route := ⟨rfl⟩

/-! ## Section 1: Rotated Coordinates -/

/-- Right-moving rotated coordinate `u(t) = (t + s(t)) / 2`. -/
noncomputable def rotU (s : Route) (t : ℝ≥0) : ℝ :=
  ((t : ℝ) + s.val t) / 2

/-- Left-moving rotated coordinate `v(t) = (t - s(t)) / 2`. -/
noncomputable def rotV (s : Route) (t : ℝ≥0) : ℝ :=
  ((t : ℝ) - s.val t) / 2

lemma rotU_zero (s : Route) : rotU s 0 = 0 := by
  simp [rotU, s.prop.1]

lemma rotV_zero (s : Route) : rotV s 0 = 0 := by
  simp [rotV, s.prop.1]

lemma rotU_add_rotV (s : Route) (t : ℝ≥0) : rotU s t + rotV s t = (t : ℝ) := by
  unfold rotU rotV; ring

lemma rotU_sub_rotV (s : Route) (t : ℝ≥0) : rotU s t - rotV s t = s.val t := by
  unfold rotU rotV; ring

lemma route_abs_sub_le (s : Route) (t₁ t₂ : ℝ≥0) :
    |s.val t₂ - s.val t₁| ≤ |(t₂ : ℝ) - (t₁ : ℝ)| := by
  have h := s.prop.2.dist_le_mul t₂ t₁
  simpa [Real.dist_eq, NNReal.dist_eq] using h

lemma rotU_mono (s : Route) : Monotone (rotU s) := by
  intro t₁ t₂ hle
  have habs := route_abs_sub_le s t₁ t₂
  have hdiff : |(t₂ : ℝ) - (t₁ : ℝ)| = (t₂ : ℝ) - (t₁ : ℝ) :=
    abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hle))
  rw [hdiff, abs_le] at habs
  unfold rotU
  linarith

lemma rotV_mono (s : Route) : Monotone (rotV s) := by
  intro t₁ t₂ hle
  have habs := route_abs_sub_le s t₁ t₂
  have hdiff : |(t₂ : ℝ) - (t₁ : ℝ)| = (t₂ : ℝ) - (t₁ : ℝ) :=
    abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hle))
  rw [hdiff, abs_le] at habs
  unfold rotV
  linarith

lemma rotU_nonneg (s : Route) (t : ℝ≥0) : 0 ≤ rotU s t := by
  rw [← rotU_zero s]
  exact rotU_mono s (bot_le : (0 : ℝ≥0) ≤ t)

lemma rotV_nonneg (s : Route) (t : ℝ≥0) : 0 ≤ rotV s t := by
  rw [← rotV_zero s]
  exact rotV_mono s (bot_le : (0 : ℝ≥0) ≤ t)

lemma rotU_le_self (s : Route) (t : ℝ≥0) : rotU s t ≤ (t : ℝ) := by
  have hv := rotV_nonneg s t
  have hsum := rotU_add_rotV s t
  linarith

lemma rotV_le_self (s : Route) (t : ℝ≥0) : rotV s t ≤ (t : ℝ) := by
  have hu := rotU_nonneg s t
  have hsum := rotU_add_rotV s t
  linarith

lemma rotU_sub_le (s : Route) {t₁ t₂ : ℝ≥0} (hle : t₁ ≤ t₂) :
    rotU s t₂ - rotU s t₁ ≤ (t₂ : ℝ) - (t₁ : ℝ) := by
  have hv := rotV_mono s hle
  have h1 := rotU_add_rotV s t₁
  have h2 := rotU_add_rotV s t₂
  linarith

lemma rotV_sub_le (s : Route) {t₁ t₂ : ℝ≥0} (hle : t₁ ≤ t₂) :
    rotV s t₂ - rotV s t₁ ≤ (t₂ : ℝ) - (t₁ : ℝ) := by
  have hu := rotU_mono s hle
  have h1 := rotU_add_rotV s t₁
  have h2 := rotU_add_rotV s t₂
  linarith

lemma continuous_rotU (s : Route) : Continuous (rotU s) := by
  unfold rotU
  exact (NNReal.continuous_coe.add s.val.continuous).div_const 2

lemma continuous_rotV (s : Route) : Continuous (rotV s) := by
  unfold rotV
  exact (NNReal.continuous_coe.sub s.val.continuous).div_const 2

lemma continuous_eval_route (t : ℝ≥0) : Continuous (fun s : Route => s.val t) :=
  (continuous_eval_const t).comp continuous_subtype_val

lemma continuous_rotU_route (t : ℝ≥0) : Continuous (fun s : Route => rotU s t) :=
  (continuous_const.add (continuous_eval_route t)).div_const 2

lemma continuous_rotV_route (t : ℝ≥0) : Continuous (fun s : Route => rotV s t) :=
  (continuous_const.sub (continuous_eval_route t)).div_const 2

/-! ## Section 2: Lattice Cells, Closed-Form Staircase, and Borel Measurability -/

/-- The curve `(rotU s, rotV s)` visits the integer lattice cell `(i, j)`. -/
def hitsCell (s : Route) (i j : ℕ) : Prop :=
  ∃ t : ℝ≥0, ⌊rotU s t⌋₊ = i ∧ ⌊rotV s t⌋₊ = j

lemma floor_eq_iff_nonneg {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    ⌊x⌋₊ = n ↔ (n : ℝ) ≤ x ∧ x < (n : ℝ) + 1 := by
  constructor
  · rintro rfl
    exact ⟨Nat.floor_le hx, Nat.lt_floor_add_one x⟩
  · rintro ⟨h1, h2⟩
    exact (Nat.floor_eq_iff hx).mpr ⟨h1, h2⟩

/-- Rational characterization of `hitsCell`: because `rotU s` and `rotV s` are continuous and
monotone, any time in `[i, i+1) × [j, j+1)` extends to a non-degenerate right-open interval
containing a nonnegative rational `q : ℚ≥0`. -/
lemma hitsCell_iff_exists_rat (s : Route) (i j : ℕ) :
    hitsCell s i j ↔
      ∃ q : ℚ≥0,
        (i : ℝ) ≤ rotU s (q : ℝ≥0) ∧ rotU s (q : ℝ≥0) < (i : ℝ) + 1 ∧
        (j : ℝ) ≤ rotV s (q : ℝ≥0) ∧ rotV s (q : ℝ≥0) < (j : ℝ) + 1 := by
  constructor
  · rintro ⟨t, hu, hv⟩
    rw [floor_eq_iff_nonneg (rotU_nonneg s t)] at hu
    rw [floor_eq_iff_nonneg (rotV_nonneg s t)] at hv
    have hopen : IsOpen {τ : ℝ≥0 | rotU s τ < (i : ℝ) + 1 ∧ rotV s τ < (j : ℝ) + 1} :=
      (isOpen_lt (continuous_rotU s) continuous_const).inter
        (isOpen_lt (continuous_rotV s) continuous_const)
    have hmem : t ∈ {τ : ℝ≥0 | rotU s τ < (i : ℝ) + 1 ∧ rotV s τ < (j : ℝ) + 1} := ⟨hu.2, hv.2⟩
    obtain ⟨δ, hδpos, hball⟩ := Metric.isOpen_iff.mp hopen t hmem
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show (t : ℝ) < (t : ℝ) + δ by linarith)
    have hq0 : (0 : ℚ) ≤ q := by
      have : (0 : ℝ) ≤ (q : ℝ) := le_trans t.coe_nonneg hq1.le
      exact_mod_cast this
    let qnn : ℚ≥0 := ⟨q, hq0⟩
    have hqcoe : ((qnn : ℝ≥0) : ℝ) = (q : ℝ) := rfl
    have htq : t ≤ (qnn : ℝ≥0) := by
      rw [← NNReal.coe_le_coe, hqcoe]
      exact hq1.le
    have hdist : dist (qnn : ℝ≥0) t < δ := by
      rw [NNReal.dist_eq, hqcoe, abs_of_nonneg (by linarith)]
      linarith
    have hlt := hball hdist
    refine ⟨qnn, hu.1.trans (rotU_mono s htq), hlt.1, hv.1.trans (rotV_mono s htq), hlt.2⟩
  · rintro ⟨q, hu1, hu2, hv1, hv2⟩
    refine ⟨(q : ℝ≥0), ?_, ?_⟩
    · exact (floor_eq_iff_nonneg (rotU_nonneg s _) i).mpr ⟨hu1, hu2⟩
    · exact (floor_eq_iff_nonneg (rotV_nonneg s _) j).mpr ⟨hv1, hv2⟩

lemma measurableSet_hitsCell (i j : ℕ) : MeasurableSet {s : Route | hitsCell s i j} := by
  have heq : {s : Route | hitsCell s i j} =
      ⋃ q : ℚ≥0,
        ({s : Route | (i : ℝ) ≤ rotU s (q : ℝ≥0)} ∩
         {s : Route | rotU s (q : ℝ≥0) < (i : ℝ) + 1}) ∩
        ({s : Route | (j : ℝ) ≤ rotV s (q : ℝ≥0)} ∩
         {s : Route | rotV s (q : ℝ≥0) < (j : ℝ) + 1}) := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, hitsCell_iff_exists_rat]
    constructor
    · rintro ⟨q, h1, h2, h3, h4⟩; exact ⟨q, ⟨h1, h2⟩, ⟨h3, h4⟩⟩
    · rintro ⟨q, ⟨h1, h2⟩, ⟨h3, h4⟩⟩; exact ⟨q, h1, h2, h3, h4⟩
  rw [heq]
  refine MeasurableSet.iUnion fun q => ?_
  have h1 : MeasurableSet {s : Route | (i : ℝ) ≤ rotU s (q : ℝ≥0)} :=
    (isClosed_le continuous_const (continuous_rotU_route (q : ℝ≥0))).measurableSet
  have h2 : MeasurableSet {s : Route | rotU s (q : ℝ≥0) < (i : ℝ) + 1} :=
    (isOpen_lt (continuous_rotU_route (q : ℝ≥0)) continuous_const).measurableSet
  have h3 : MeasurableSet {s : Route | (j : ℝ) ≤ rotV s (q : ℝ≥0)} :=
    (isClosed_le continuous_const (continuous_rotV_route (q : ℝ≥0))).measurableSet
  have h4 : MeasurableSet {s : Route | rotV s (q : ℝ≥0) < (j : ℝ) + 1} :=
    (isOpen_lt (continuous_rotV_route (q : ℝ≥0)) continuous_const).measurableSet
  exact (h1.inter h2).inter (h3.inter h4)

/-- A monotone curve visits at most one lattice cell on any diagonal `i + j = k`. -/
lemma hitsCell_diag_unique {s : Route} {i₁ j₁ i₂ j₂ : ℕ}
    (h1 : hitsCell s i₁ j₁) (h2 : hitsCell s i₂ j₂) (hsum : i₁ + j₁ = i₂ + j₂) :
    i₁ = i₂ := by
  obtain ⟨t₁, hu1, hv1⟩ := h1
  obtain ⟨t₂, hu2, hv2⟩ := h2
  rcases le_total t₁ t₂ with hle | hle
  · have hi : i₁ ≤ i₂ := hu1 ▸ hu2 ▸ Nat.floor_mono (rotU_mono s hle)
    have hj : j₁ ≤ j₂ := hv1 ▸ hv2 ▸ Nat.floor_mono (rotV_mono s hle)
    omega
  · have hi : i₂ ≤ i₁ := hu2 ▸ hu1 ▸ Nat.floor_mono (rotU_mono s hle)
    have hj : j₂ ≤ j₁ := hv2 ▸ hv1 ▸ Nat.floor_mono (rotV_mono s hle)
    omega

/-- At integer time `k`, `⌊u(k)⌋ + ⌊v(k)⌋` is either `k` or `k - 1`. -/
lemma floor_rotU_add_floor_rotV_bounds (s : Route) (k : ℕ) :
    ⌊rotU s (k : ℝ≥0)⌋₊ + ⌊rotV s (k : ℝ≥0)⌋₊ ≤ k ∧
      k ≤ ⌊rotU s (k : ℝ≥0)⌋₊ + ⌊rotV s (k : ℝ≥0)⌋₊ + 1 := by
  have hu_le : (⌊rotU s (k : ℝ≥0)⌋₊ : ℝ) ≤ rotU s (k : ℝ≥0) := Nat.floor_le (rotU_nonneg s _)
  have hv_le : (⌊rotV s (k : ℝ≥0)⌋₊ : ℝ) ≤ rotV s (k : ℝ≥0) := Nat.floor_le (rotV_nonneg s _)
  have hu_lt : rotU s (k : ℝ≥0) < (⌊rotU s (k : ℝ≥0)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  have hv_lt : rotV s (k : ℝ≥0) < (⌊rotV s (k : ℝ≥0)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  have hsum : rotU s (k : ℝ≥0) + rotV s (k : ℝ≥0) = (k : ℝ) := by
    simpa using rotU_add_rotV s (k : ℝ≥0)
  have h1 : ((⌊rotU s (k : ℝ≥0)⌋₊ + ⌊rotV s (k : ℝ≥0)⌋₊ : ℕ) : ℝ) ≤ (k : ℝ) := by
    push_cast; linarith
  have h2 : (k : ℝ) < ((⌊rotU s (k : ℝ≥0)⌋₊ + ⌊rotV s (k : ℝ≥0)⌋₊ + 2 : ℕ) : ℝ) := by
    push_cast; linarith
  have h1' : ⌊rotU s (k : ℝ≥0)⌋₊ + ⌊rotV s (k : ℝ≥0)⌋₊ ≤ k := by exact_mod_cast h1
  have h2' : k < ⌊rotU s (k : ℝ≥0)⌋₊ + ⌊rotV s (k : ℝ≥0)⌋₊ + 2 := by exact_mod_cast h2
  omega

/-- Closed-form deterministic staircase coordinate `gridU s k` on diagonal `k`:
takes `i = ⌊u(k)⌋₊` when the curve hits `(i, k - i)` and `i + 1` otherwise (which covers both
the `(i + 1, k - i - 1)` crossing and the `(+1, 0)`-first fill of a simultaneous diagonal jump). -/
noncomputable def gridU (s : Route) (k : ℕ) : ℕ :=
  letI := Classical.propDecidable
  if hitsCell s ⌊rotU s (k : ℝ≥0)⌋₊ (k - ⌊rotU s (k : ℝ≥0)⌋₊) then
    ⌊rotU s (k : ℝ≥0)⌋₊
  else
    ⌊rotU s (k : ℝ≥0)⌋₊ + 1

/-- The complementary staircase coordinate `gridV s k = k - gridU s k`. -/
noncomputable def gridV (s : Route) (k : ℕ) : ℕ :=
  k - gridU s k

/-- The discretized unit-speed `±1` integer-grid path `gridStep s k = gridU s k - gridV s k`. -/
noncomputable def gridStep (s : Route) (k : ℕ) : ℤ :=
  2 * (gridU s k : ℤ) - (k : ℤ)

lemma gridU_zero (s : Route) : gridU s 0 = 0 := by
  classical
  have h0 : ⌊rotU s (0 : ℝ≥0)⌋₊ = 0 := by simp [rotU_zero]
  have hv0 : ⌊rotV s (0 : ℝ≥0)⌋₊ = 0 := by simp [rotV_zero]
  have hhit : hitsCell s 0 0 := ⟨0, h0, hv0⟩
  unfold gridU
  simp [h0, hhit]

lemma gridStep_zero (s : Route) : gridStep s 0 = 0 := by
  simp [gridStep, gridU_zero]

lemma gridU_le (s : Route) (k : ℕ) : gridU s k ≤ k := by
  classical
  set i := ⌊rotU s (k : ℝ≥0)⌋₊
  set j := ⌊rotV s (k : ℝ≥0)⌋₊
  have hb := floor_rotU_add_floor_rotV_bounds s k
  unfold gridU
  split_ifs with h
  · omega
  · by_cases hik : i = k
    · exfalso
      have hj0 : j = 0 := by omega
      have hhit : hitsCell s i (k - i) := ⟨(k : ℝ≥0), rfl, by rw [hik, Nat.sub_self]; exact hj0⟩
      exact h hhit
    · omega

lemma gridU_add_gridV (s : Route) (k : ℕ) : gridU s k + gridV s k = k :=
  Nat.add_sub_of_le (gridU_le s k)

lemma gridStep_eq_sub (s : Route) (k : ℕ) :
    gridStep s k = (gridU s k : ℤ) - (gridV s k : ℤ) := by
  have h := gridU_add_gridV s k
  unfold gridStep
  omega

/-- Every lattice cell `(a, b)` visited by `(rotU s, rotV s)` is hit by `gridU` at `k = a + b`. -/
lemma gridU_eq_of_hitsCell {s : Route} {a b : ℕ} (h : hitsCell s a b) :
    gridU s (a + b) = a := by
  classical
  obtain ⟨t₀, hua, hvb⟩ := h
  set k := a + b
  set i := ⌊rotU s (k : ℝ≥0)⌋₊
  set j := ⌊rotV s (k : ℝ≥0)⌋₊
  have hkt : (k : ℝ≥0) ≤ t₀ := by
    rw [← NNReal.coe_le_coe]
    have ha : (a : ℝ) ≤ rotU s t₀ := hua ▸ Nat.floor_le (rotU_nonneg s t₀)
    have hb : (b : ℝ) ≤ rotV s t₀ := hvb ▸ Nat.floor_le (rotV_nonneg s t₀)
    have hsum := rotU_add_rotV s t₀
    show (a + b : ℕ) ≤ (t₀ : ℝ)
    push_cast
    linarith
  have hia : i ≤ a := hua ▸ Nat.floor_mono (rotU_mono s hkt)
  have hjb : j ≤ b := hvb ▸ Nat.floor_mono (rotV_mono s hkt)
  have hbounds := floor_rotU_add_floor_rotV_bounds s k
  unfold gridU
  by_cases heq : i = a
  · have hhit : hitsCell s i (k - i) := by
      have hsub : k - a = b := by omega
      rw [heq, hsub]
      exact ⟨t₀, hua, hvb⟩
    rw [if_pos hhit]
    exact heq
  · have hi_eq : i + 1 = a := by omega
    have hno : ¬ hitsCell s i (k - i) := by
      intro hhit
      have hsum_eq : i + (k - i) = a + b := by omega
      have := hitsCell_diag_unique hhit ⟨t₀, hua, hvb⟩ hsum_eq
      omega
    rw [if_neg hno]
    exact hi_eq

/-- Unit-speed monotonicity of `gridU`: each step increases `gridU` by `0` or `1`. -/
lemma gridU_step_bounds (s : Route) (k : ℕ) :
    gridU s k ≤ gridU s (k + 1) ∧ gridU s (k + 1) ≤ gridU s k + 1 := by
  classical
  set i₀ := ⌊rotU s (k : ℝ≥0)⌋₊
  set j₀ := ⌊rotV s (k : ℝ≥0)⌋₊
  set i₁ := ⌊rotU s ((k + 1 : ℕ) : ℝ≥0)⌋₊
  set j₁ := ⌊rotV s ((k + 1 : ℕ) : ℝ≥0)⌋₊
  have hk_le : (k : ℝ≥0) ≤ ((k + 1 : ℕ) : ℝ≥0) := by exact_mod_cast Nat.le_succ k
  have hi_le : i₀ ≤ i₁ := Nat.floor_mono (rotU_mono s hk_le)
  have hj_le : j₀ ≤ j₁ := Nat.floor_mono (rotV_mono s hk_le)
  have hi_up : i₁ ≤ i₀ + 1 := by
    have hstep := rotU_sub_le s hk_le
    have hlt : rotU s (k : ℝ≥0) < (i₀ : ℝ) + 1 := Nat.lt_floor_add_one _
    have hlt1 : rotU s ((k + 1 : ℕ) : ℝ≥0) < (i₀ + 2 : ℕ) := by
      push_cast at hstep ⊢; linarith
    have := (Nat.floor_lt (rotU_nonneg s ((k + 1 : ℕ) : ℝ≥0))).mpr hlt1
    omega
  have hj_up : j₁ ≤ j₀ + 1 := by
    have hstep := rotV_sub_le s hk_le
    have hlt : rotV s (k : ℝ≥0) < (j₀ : ℝ) + 1 := Nat.lt_floor_add_one _
    have hlt1 : rotV s ((k + 1 : ℕ) : ℝ≥0) < (j₀ + 2 : ℕ) := by
      push_cast at hstep ⊢; linarith
    have := (Nat.floor_lt (rotV_nonneg s ((k + 1 : ℕ) : ℝ≥0))).mpr hlt1
    omega
  have hb0 := floor_rotU_add_floor_rotV_bounds s k
  have hb1 := floor_rotU_add_floor_rotV_bounds s (k + 1)
  unfold gridU
  -- Split on whether hitsCell s i₀ (k - i₀) holds
  by_cases h0 : hitsCell s i₀ (k - i₀)
  · rw [if_pos h0]
    -- Goal: i₀ ≤ gridU s (k + 1) ∧ gridU s (k + 1) ≤ i₀ + 1
    by_cases hi_eq : i₁ = i₀
    · split_ifs <;> omega
    · have hi1_eq : i₁ = i₀ + 1 := by omega
      -- We show hitsCell s i₁ (k + 1 - i₁) must hold so gridU s (k + 1) = i₁ = i₀ + 1.
      have h1 : hitsCell s i₁ (k + 1 - i₁) := by
        by_cases hsum0 : i₀ + j₀ = k
        · -- Then u(k) = i₀, so u(k+1) ≤ i₀ + 1, hence u(k+1) = i₀ + 1 and v(k+1) = j₀.
          have hu0_ge : (i₀ : ℝ) ≤ rotU s (k : ℝ≥0) := Nat.floor_le (rotU_nonneg s _)
          have hv0_ge : (j₀ : ℝ) ≤ rotV s (k : ℝ≥0) := Nat.floor_le (rotV_nonneg s _)
          have hsum_r : rotU s (k : ℝ≥0) + rotV s (k : ℝ≥0) = (k : ℝ) := by
            simpa using rotU_add_rotV s (k : ℝ≥0)
          have hu0_eq : rotU s (k : ℝ≥0) = (i₀ : ℝ) := by
            have : (i₀ : ℝ) + (j₀ : ℝ) = (k : ℝ) := by exact_mod_cast hsum0
            linarith
          have hu1_le : rotU s ((k + 1 : ℕ) : ℝ≥0) ≤ (i₀ : ℝ) + 1 := by
            have hstep := rotU_sub_le s hk_le
            have hk1r : (((k + 1 : ℕ) : ℝ≥0) : ℝ) = (k : ℝ) + 1 := by push_cast; rfl
            have hkr : ((k : ℝ≥0) : ℝ) = (k : ℝ) := by simp
            rw [hk1r, hkr] at hstep
            linarith
          have hu1_ge : (i₀ : ℝ) + 1 ≤ rotU s ((k + 1 : ℕ) : ℝ≥0) := by
            have := Nat.floor_le (rotU_nonneg s ((k + 1 : ℕ) : ℝ≥0))
            have : ((i₁ : ℕ) : ℝ) = (i₀ : ℝ) + 1 := by exact_mod_cast hi1_eq
            linarith
          have hv1_eq : rotV s ((k + 1 : ℕ) : ℝ≥0) = (j₀ : ℝ) := by
            have hsum1 : rotU s ((k + 1 : ℕ) : ℝ≥0) + rotV s ((k + 1 : ℕ) : ℝ≥0) = (k : ℝ) + 1 := by
              simpa using rotU_add_rotV s ((k + 1 : ℕ) : ℝ≥0)
            have : (i₀ : ℝ) + (j₀ : ℝ) = (k : ℝ) := by exact_mod_cast hsum0
            linarith
          have hj1_eq : j₁ = j₀ := by
            exact (floor_eq_iff_nonneg (rotV_nonneg s _) j₀).mpr ⟨by linarith, by linarith⟩
          refine ⟨((k + 1 : ℕ) : ℝ≥0), rfl, ?_⟩
          have : k + 1 - i₁ = j₁ := by omega
          rw [this]
        · -- i₀ + j₀ = k - 1, and h0 gives t* witnessing (i₀, j₀ + 1).
          obtain ⟨tstar, hustar, hvstar⟩ := h0
          have hk1_le : tstar ≤ ((k + 1 : ℕ) : ℝ≥0) := by
            by_contra hgt
            push Not at hgt
            have : i₁ ≤ i₀ := hustar ▸ Nat.floor_mono (rotU_mono s hgt.le)
            omega
          have hj1_ge : k - i₀ ≤ j₁ := hvstar ▸ Nat.floor_mono (rotV_mono s hk1_le)
          have hj1_eq : j₁ = j₀ + 1 := by omega
          refine ⟨((k + 1 : ℕ) : ℝ≥0), rfl, ?_⟩
          have : k + 1 - i₁ = j₁ := by omega
          rw [this]
      rw [if_pos h1]
      omega
  · rw [if_neg h0]
    -- h0 fails, so i₀ + j₀ = k - 1 (otherwise t = k witnesses hitsCell s i₀ (k - i₀)).
    have hsum0 : i₀ + j₀ + 1 = k := by
      by_contra hne
      have heq : i₀ + j₀ = k := by omega
      exact h0 ⟨(k : ℝ≥0), rfl, by show j₀ = k - i₀; omega⟩
    -- Goal: i₀ + 1 ≤ gridU s (k + 1) ∧ gridU s (k + 1) ≤ i₀ + 2
    by_cases hi_eq : i₁ = i₀
    · -- Show ¬ hitsCell s i₁ (k + 1 - i₁): otherwise IVT on rotV hits (i₀, j₀ + 1).
      have h1 : ¬ hitsCell s i₁ (k + 1 - i₁) := by
        rintro ⟨t₂, hu2, hv2⟩
        have hkj2 : k + 1 - i₁ = j₀ + 2 := by omega
        rw [hi_eq] at hu2
        rw [hkj2] at hv2
        have hu2_lt : rotU s t₂ < (i₀ : ℝ) + 1 := (floor_eq_iff_nonneg (rotU_nonneg s t₂) i₀).mp hu2 |>.2
        have hv2_ge : (j₀ : ℝ) + 2 ≤ rotV s t₂ := by
          have := (floor_eq_iff_nonneg (rotV_nonneg s t₂) (j₀ + 2)).mp hv2 |>.1
          push_cast at this; linarith
        have hv0_lt : rotV s (k : ℝ≥0) < (j₀ : ℝ) + 1 := Nat.lt_floor_add_one _
        have hkt2 : (k : ℝ≥0) ≤ t₂ := by
          by_contra hgt
          push Not at hgt
          have := rotV_mono s hgt.le
          linarith
        have hmem_Icc : ((j₀ : ℝ) + 1) ∈ Set.Icc (rotV s (k : ℝ≥0)) (rotV s t₂) :=
          ⟨hv0_lt.le, by linarith⟩
        obtain ⟨t₁, ht1_mem, ht1_eq⟩ := intermediate_value_Icc hkt2
          (continuous_rotV s).continuousOn hmem_Icc
        have hu1_ge : (i₀ : ℝ) ≤ rotU s t₁ :=
          (Nat.floor_le (rotU_nonneg s (k : ℝ≥0))).trans (rotU_mono s ht1_mem.1)
        have hu1_lt : rotU s t₁ < (i₀ : ℝ) + 1 :=
          lt_of_le_of_lt (rotU_mono s ht1_mem.2) hu2_lt
        have hhit : hitsCell s i₀ (k - i₀) := by
          refine ⟨t₁, (floor_eq_iff_nonneg (rotU_nonneg s t₁) i₀).mpr ⟨hu1_ge, hu1_lt⟩, ?_⟩
          have : k - i₀ = j₀ + 1 := by omega
          rw [this]
          exact (floor_eq_iff_nonneg (rotV_nonneg s t₁) (j₀ + 1)).mpr
            ⟨by push_cast; linarith, by push_cast; linarith⟩
        exact h0 hhit
      rw [if_neg h1]
      omega
    · split_ifs <;> omega

lemma gridStep_step_pm_one (s : Route) (k : ℕ) :
    gridStep s (k + 1) = gridStep s k + 1 ∨ gridStep s (k + 1) = gridStep s k - 1 := by
  have ⟨h1, h2⟩ := gridU_step_bounds s k
  unfold gridStep
  omega

lemma measurable_gridU (k : ℕ) : Measurable (fun s : Route => gridU s k) := by
  classical
  refine measurable_to_countable' fun n => ?_
  have heq : (fun s : Route => gridU s k) ⁻¹' {n} =
      ({s : Route | ⌊rotU s (k : ℝ≥0)⌋₊ = n} ∩ {s : Route | hitsCell s n (k - n)}) ∪
      ⋃ (m : ℕ) (_ : m + 1 = n),
        ({s : Route | ⌊rotU s (k : ℝ≥0)⌋₊ = m} ∩ {s : Route | hitsCell s m (k - m)}ᶜ) := by
    ext s
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_inter_iff,
      Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_compl_iff]
    unfold gridU
    constructor
    · intro h
      split_ifs at h with hh
      · left; exact ⟨h, h ▸ hh⟩
      · right; exact ⟨⌊rotU s (k : ℝ≥0)⌋₊, h, rfl, hh⟩
    · rintro (⟨h1, h2⟩ | ⟨m, rfl, h1, h2⟩)
      · rw [if_pos (h1.symm ▸ h2), h1]
      · rw [if_neg (h1.symm ▸ h2), h1]
  rw [heq]
  have hfloor : ∀ m : ℕ, MeasurableSet {s : Route | ⌊rotU s (k : ℝ≥0)⌋₊ = m} := fun m =>
    (Nat.measurable_floor.comp (continuous_rotU_route (k : ℝ≥0)).measurable)
      (measurableSet_singleton m)
  refine ((hfloor n).inter (measurableSet_hitsCell n (k - n))).union ?_
  refine MeasurableSet.iUnion fun m => MeasurableSet.iUnion fun _ => ?_
  exact (hfloor m).inter (measurableSet_hitsCell m (k - m)).compl

lemma measurable_gridStep (k : ℕ) : Measurable (fun s : Route => gridStep s k) := by
  have h1 : Measurable (fun s : Route => (gridU s k : ℤ)) :=
    measurable_of_countable (fun n : ℕ => (n : ℤ)) |>.comp (measurable_gridU k)
  exact (measurable_const.mul h1).sub measurable_const

/-! ## Section 3: Pointwise Dominance in All 4 Orientations -/

/-- Discrete first-hitting time on unit-speed integer-grid paths. -/
noncomputable def gridFirstHit (a b : ℤ) (x y : ℕ → ℤ) : ℝ≥0∞ :=
  ⨅ k : {k : ℕ // a * x k = 2 + b * y k}, (k : ℝ≥0∞)

/-- Average over the 4 local orientation pairs for discrete grid paths. -/
noncomputable def gridOrientationMean (x y : ℕ → ℤ) : ℝ≥0∞ :=
  (gridFirstHit 1 1 x y + gridFirstHit 1 (-1) x y +
   gridFirstHit (-1) 1 x y + gridFirstHit (-1) (-1) x y) / 4

/-- Pointwise dominance for each of the 4 orientation pairs `(a, b) ∈ {±1}²`. -/
theorem gridFirstHit_le_firstHit {a b : ℤ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1)
    (f g : Route) :
    gridFirstHit a b (gridStep f) (gridStep g) ≤ firstHit (a : ℝ) (b : ℝ) f g := by
  refine le_iInf fun ⟨t₀, ht₀⟩ => ?_
  set uf := rotU f t₀
  set vf := rotV f t₀
  set ug := rotU g t₀
  set vg := rotV g t₀
  have huf0 : 0 ≤ uf := rotU_nonneg f t₀
  have hvf0 : 0 ≤ vf := rotV_nonneg f t₀
  have hug0 : 0 ≤ ug := rotU_nonneg g t₀
  have hvg0 : 0 ≤ vg := rotV_nonneg g t₀
  have hsumf : uf + vf = (t₀ : ℝ) := rotU_add_rotV f t₀
  have hsubf : uf - vf = f.val t₀ := rotU_sub_rotV f t₀
  have hsubg : ug - vg = g.val t₀ := rotU_sub_rotV g t₀
  have hsumg : ug + vg = (t₀ : ℝ) := rotU_add_rotV g t₀
  set k : ℕ := ⌊uf⌋₊ + ⌊vf⌋₊
  have hk_le_t : (k : ℝ≥0∞) ≤ (t₀ : ℝ≥0∞) := by
    have hk_real : (k : ℝ) ≤ (t₀ : ℝ) := by
      have h1 : (⌊uf⌋₊ : ℝ) ≤ uf := Nat.floor_le huf0
      have h2 : (⌊vf⌋₊ : ℝ) ≤ vf := Nat.floor_le hvf0
      show ((⌊uf⌋₊ + ⌊vf⌋₊ : ℕ) : ℝ) ≤ (t₀ : ℝ)
      push_cast; linarith
    have hk_nn : (k : ℝ≥0) ≤ t₀ := by exact_mod_cast hk_real
    exact_mod_cast hk_nn
  have hgf : gridU f k = ⌊uf⌋₊ := gridU_eq_of_hitsCell ⟨t₀, rfl, rfl⟩
  have hstepf : gridStep f k = (⌊uf⌋₊ : ℤ) - (⌊vf⌋₊ : ℤ) := by
    unfold gridStep; rw [hgf]; omega
  -- In all 4 sign combinations, (uf, vf) and (ug, vg) differ by a shift of ±1 and optional swap.
  have hhit_k : a * gridStep f k = 2 + b * gridStep g k := by
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · -- a = 1, b = 1: f t₀ = 2 + g t₀ => uf = ug + 1, vg = vf + 1
      have huf_eq : uf = ug + 1 := by push_cast at ht₀; linarith
      have hvg_eq : vg = vf + 1 := by push_cast at ht₀; linarith
      have hf1 : ⌊uf⌋₊ = ⌊ug⌋₊ + 1 := by rw [huf_eq, Nat.floor_add_one hug0]
      have hf2 : ⌊vg⌋₊ = ⌊vf⌋₊ + 1 := by rw [hvg_eq, Nat.floor_add_one hvf0]
      have hk_g : ⌊ug⌋₊ + ⌊vg⌋₊ = k := by omega
      have hgg : gridU g k = ⌊ug⌋₊ := by
        rw [← hk_g]; exact gridU_eq_of_hitsCell ⟨t₀, rfl, rfl⟩
      have hstepg : gridStep g k = (⌊ug⌋₊ : ℤ) - (⌊vg⌋₊ : ℤ) := by
        unfold gridStep; rw [hgg]; omega
      omega
    · -- a = 1, b = -1: f t₀ = 2 - g t₀ => uf = vg + 1, ug = vf + 1
      have huf_eq : uf = vg + 1 := by push_cast at ht₀; linarith
      have hug_eq : ug = vf + 1 := by push_cast at ht₀; linarith
      have hf1 : ⌊uf⌋₊ = ⌊vg⌋₊ + 1 := by rw [huf_eq, Nat.floor_add_one hvg0]
      have hf2 : ⌊ug⌋₊ = ⌊vf⌋₊ + 1 := by rw [hug_eq, Nat.floor_add_one hvf0]
      have hk_g : ⌊ug⌋₊ + ⌊vg⌋₊ = k := by omega
      have hgg : gridU g k = ⌊ug⌋₊ := by
        rw [← hk_g]; exact gridU_eq_of_hitsCell ⟨t₀, rfl, rfl⟩
      have hstepg : gridStep g k = (⌊ug⌋₊ : ℤ) - (⌊vg⌋₊ : ℤ) := by
        unfold gridStep; rw [hgg]; omega
      omega
    · -- a = -1, b = 1: -f t₀ = 2 + g t₀ => vf = ug + 1, vg = uf + 1
      have hvf_eq : vf = ug + 1 := by push_cast at ht₀; linarith
      have hvg_eq : vg = uf + 1 := by push_cast at ht₀; linarith
      have hf1 : ⌊vf⌋₊ = ⌊ug⌋₊ + 1 := by rw [hvf_eq, Nat.floor_add_one hug0]
      have hf2 : ⌊vg⌋₊ = ⌊uf⌋₊ + 1 := by rw [hvg_eq, Nat.floor_add_one huf0]
      have hk_g : ⌊ug⌋₊ + ⌊vg⌋₊ = k := by omega
      have hgg : gridU g k = ⌊ug⌋₊ := by
        rw [← hk_g]; exact gridU_eq_of_hitsCell ⟨t₀, rfl, rfl⟩
      have hstepg : gridStep g k = (⌊ug⌋₊ : ℤ) - (⌊vg⌋₊ : ℤ) := by
        unfold gridStep; rw [hgg]; omega
      omega
    · -- a = -1, b = -1: -f t₀ = 2 - g t₀ => vf = vg + 1, ug = uf + 1
      have hvf_eq : vf = vg + 1 := by push_cast at ht₀; linarith
      have hug_eq : ug = uf + 1 := by push_cast at ht₀; linarith
      have hf1 : ⌊vf⌋₊ = ⌊vg⌋₊ + 1 := by rw [hvf_eq, Nat.floor_add_one hvg0]
      have hf2 : ⌊ug⌋₊ = ⌊uf⌋₊ + 1 := by rw [hug_eq, Nat.floor_add_one huf0]
      have hk_g : ⌊ug⌋₊ + ⌊vg⌋₊ = k := by omega
      have hgg : gridU g k = ⌊ug⌋₊ := by
        rw [← hk_g]; exact gridU_eq_of_hitsCell ⟨t₀, rfl, rfl⟩
      have hstepg : gridStep g k = (⌊ug⌋₊ : ℤ) - (⌊vg⌋₊ : ℤ) := by
        unfold gridStep; rw [hgg]; omega
      omega
  exact (iInf_le (fun m : {k : ℕ // a * gridStep f k = 2 + b * gridStep g k} => (m.val : ℝ≥0∞))
    ⟨k, hhit_k⟩).trans hk_le_t

/-- Pointwise dominance of the 4-orientation average for all continuous 1-Lipschitz routes. -/
theorem gridOrientationMean_le_orientationMean (f g : Route) :
    gridOrientationMean (gridStep f) (gridStep g) ≤ orientationMean f g := by
  unfold gridOrientationMean orientationMean
  have h11 := gridFirstHit_le_firstHit (a := 1) (b := 1) (Or.inl rfl) (Or.inl rfl) f g
  have h1m := gridFirstHit_le_firstHit (a := 1) (b := -1) (Or.inl rfl) (Or.inr rfl) f g
  have hm1 := gridFirstHit_le_firstHit (a := -1) (b := 1) (Or.inr rfl) (Or.inl rfl) f g
  have hmm := gridFirstHit_le_firstHit (a := -1) (b := -1) (Or.inr rfl) (Or.inr rfl) f g
  norm_num at h11 h1m hm1 hmm
  exact ENNReal.div_le_div_right (add_le_add (add_le_add (add_le_add h11 h1m) hm1) hmm) 4

/-! ## Section 4: Binary Step Encoding and Complete Prefix-Free Trees -/

/-- Step-direction bit stream of the discretized staircase (`true` = `+1`, `false` = `-1`). -/
noncomputable def gridBits (s : Route) (k : ℕ) : Bool :=
  decide (gridU s (k + 1) = gridU s k + 1)

/-- Reconstruct an integer walk starting at `0` from an infinite `Bool` step sequence. -/
def walkOfBits (w : ℕ → Bool) : ℕ → ℤ
  | 0 => 0
  | k + 1 => walkOfBits w k + if w k then 1 else -1

lemma gridStep_eq_walkOfBits (s : Route) (k : ℕ) :
    gridStep s k = walkOfBits (gridBits s) k := by
  induction k with
  | zero => exact gridStep_zero s
  | succ k ih =>
    have ⟨h1, h2⟩ := gridU_step_bounds s k
    simp only [walkOfBits, ← ih, gridBits, gridStep]
    by_cases heq : gridU s (k + 1) = gridU s k + 1
    · simp [heq]; omega
    · have h0 : gridU s (k + 1) = gridU s k := by omega
      simp [h0]; omega

lemma measurable_gridBits (k : ℕ) : Measurable (fun s : Route => gridBits s k) := by
  have hpair : Measurable (fun s : Route => (gridU s (k + 1), gridU s k)) :=
    (measurable_gridU (k + 1)).prodMk (measurable_gridU k)
  exact (measurable_of_countable (fun p : ℕ × ℕ => decide (p.1 = p.2 + 1))).comp hpair

/-- Length-`n` binary prefix of the discretized staircase. -/
noncomputable def gridPrefix (n : ℕ) (s : Route) : Fin n → Bool :=
  fun i => gridBits s i.val

lemma measurable_gridPrefix (n : ℕ) : Measurable (gridPrefix n) :=
  measurable_pi_lambda _ fun i => measurable_gridBits i.val

/-- Complete finite prefix-free binary tree (automatically complete and prefix-free by induction). -/
inductive PrefixTree : Type
  | leaf : PrefixTree
  | branch (left right : PrefixTree) : PrefixTree

/-- Leaves of a `PrefixTree`. -/
inductive PrefixTree.Leaf : PrefixTree → Type
  | here : PrefixTree.Leaf .leaf
  | inLeft {l r : PrefixTree} : PrefixTree.Leaf l → PrefixTree.Leaf (.branch l r)
  | inRight {l r : PrefixTree} : PrefixTree.Leaf r → PrefixTree.Leaf (.branch l r)
  deriving DecidableEq

/-- Explicit list of all leaves of a `PrefixTree`. -/
def PrefixTree.allLeaves : (t : PrefixTree) → List (PrefixTree.Leaf t)
  | .leaf => [.here]
  | .branch l r =>
      (l.allLeaves.map PrefixTree.Leaf.inLeft) ++ (r.allLeaves.map PrefixTree.Leaf.inRight)

lemma PrefixTree.mem_allLeaves (t : PrefixTree) (u : PrefixTree.Leaf t) :
    u ∈ t.allLeaves := by
  induction t with
  | leaf =>
    cases u; simp [allLeaves]
  | branch l r ihl ihr =>
    cases u with
    | inLeft ul => simp [allLeaves, ihl ul]
    | inRight ur => simp [allLeaves, ihr ur]

lemma PrefixTree.nodup_allLeaves (t : PrefixTree) : t.allLeaves.Nodup := by
  induction t with
  | leaf => simp [allLeaves]
  | branch l r ihl ihr =>
    simp only [allLeaves, List.nodup_append]
    refine ⟨ihl.map fun _ _ h => by cases h; rfl, ihr.map fun _ _ h => by cases h; rfl, ?_⟩
    intro x hx y hy hxy
    simp only [List.mem_map] at hx hy
    rcases hx with ⟨_, _, rfl⟩
    rcases hy with ⟨_, _, rfl⟩
    cases hxy

instance PrefixTree.instFintypeLeaf (t : PrefixTree) : Fintype (PrefixTree.Leaf t) :=
  ⟨⟨t.allLeaves, t.nodup_allLeaves⟩, t.mem_allLeaves⟩

/-- Binary word along the path from root to leaf `u`. -/
def PrefixTree.word : {t : PrefixTree} → PrefixTree.Leaf t → List Bool
  | .leaf, .here => []
  | .branch _ _, .inLeft u => false :: PrefixTree.word u
  | .branch _ _, .inRight u => true :: PrefixTree.word u

/-- Classify an infinite step stream `w : ℕ → Bool` starting at offset `d` into a leaf of `t`. -/
def PrefixTree.classifyAt : (t : PrefixTree) → ℕ → (ℕ → Bool) → PrefixTree.Leaf t
  | .leaf, _, _ => .here
  | .branch l r, d, w =>
      if w d then .inRight (r.classifyAt (d + 1) w) else .inLeft (l.classifyAt (d + 1) w)

/-- Classify an infinite step stream `w : ℕ → Bool` into its unique prefix leaf of `t`. -/
def PrefixTree.classify (t : PrefixTree) (w : ℕ → Bool) : PrefixTree.Leaf t :=
  t.classifyAt 0 w

/-- The word of `t.classifyAt d w` matches `w` at indices `d, d + 1, ...`. -/
lemma PrefixTree.word_classifyAt (t : PrefixTree) (d : ℕ) (w : ℕ → Bool) :
    ∀ (i : ℕ) (hi : i < (PrefixTree.word (t.classifyAt d w)).length),
      (PrefixTree.word (t.classifyAt d w))[i] = w (d + i) := by
  induction t generalizing d with
  | leaf =>
    intro i hi; simp [classifyAt, word] at hi
  | branch l r ihl ihr =>
    intro i hi
    by_cases hwd : w d = true
    · simp only [classifyAt, hwd, ↓reduceIte, word] at hi ⊢
      cases i with
      | zero => simpa using hwd.symm
      | succ j =>
        have := ihr (d + 1) j (by simpa using hi)
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
    · have hwf : w d = false := Bool.eq_false_iff.mpr hwd
      simp only [classifyAt, hwf, Bool.false_eq_true, ↓reduceIte, word] at hi ⊢
      cases i with
      | zero => simpa using hwf.symm
      | succ j =>
        have := ihl (d + 1) j (by simpa using hi)
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this

/-- The leaf classifier `s ↦ t.classify (gridBits s)` is Borel measurable. -/
lemma PrefixTree.measurable_classifyAt (t : PrefixTree) (d : ℕ) :
    @Measurable Route (PrefixTree.Leaf t) (borel Route) ⊤
      (fun s => t.classifyAt d (gridBits s)) := by
  let _ : MeasurableSpace (PrefixTree.Leaf t) := ⊤
  induction t generalizing d with
  | leaf =>
    exact measurable_const
  | branch l r ihl ihr =>
    let _ : MeasurableSpace (PrefixTree.Leaf l) := ⊤
    let _ : MeasurableSpace (PrefixTree.Leaf r) := ⊤
    let _ : MeasurableSpace (PrefixTree.Leaf (PrefixTree.branch l r)) := ⊤
    have hl : Measurable (fun s : Route => PrefixTree.Leaf.inLeft (r := r) (l.classifyAt (d + 1) (gridBits s))) :=
      (measurable_of_countable _).comp (ihl (d + 1))
    have hr : Measurable (fun s : Route => PrefixTree.Leaf.inRight (l := l) (r.classifyAt (d + 1) (gridBits s))) :=
      (measurable_of_countable _).comp (ihr (d + 1))
    have hcond : MeasurableSet {s : Route | gridBits s d = true} :=
      (measurable_gridBits d) (measurableSet_singleton true)
    change Measurable (fun s : Route =>
      if gridBits s d = true then
        PrefixTree.Leaf.inRight (r.classifyAt (d + 1) (gridBits s))
      else
        PrefixTree.Leaf.inLeft (l.classifyAt (d + 1) (gridBits s)))
    exact Measurable.ite hcond hr hl

/-- Uniform complete binary tree of depth `n`. -/
def PrefixTree.complete : ℕ → PrefixTree
  | 0 => .leaf
  | n + 1 => .branch (complete n) (complete n)

/-! ## Section 5: Discrete Pushforward & Prefix-Tree Lower Bound Lemmas -/

/-- **General Finite Measurable Pushforward Lemma:**
Given any finite discrete index type `ι`, any Borel-measurable classifier `leaf : Route → ι`,
and any kernel `B : ι → ι → ℝ≥0∞` lower-bounding `orientationMean`, the continuous `expectedTime μ`
is bounded below by the finite quadratic form `∑ u, ∑ v, p u * p v * B u v` where
`p u = μ (leaf ⁻¹' {u})` sums to `1`. -/
theorem expectedTime_ge_finite_quad {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [DiscreteMeasurableSpace ι]
    (leaf : Route → ι) (hleaf : Measurable leaf)
    (B : ι → ι → ℝ≥0∞)
    (hB : ∀ f g : Route, B (leaf f) (leaf g) ≤ orientationMean f g)
    (μ : Measure Route) [IsProbabilityMeasure μ] :
    (∑ u : ι, ∑ v : ι, μ (leaf ⁻¹' {u}) * μ (leaf ⁻¹' {v}) * B u v) ≤ expectedTime μ := by
  classical
  unfold expectedTime
  have hmono :
      (∫⁻ p : Route × Route, B (leaf p.1) (leaf p.2) ∂(μ.prod μ)) ≤
        ∫⁻ p : Route × Route, orientationMean p.1 p.2 ∂(μ.prod μ) :=
    lintegral_mono fun p => hB p.1 p.2
  refine le_trans ?_ hmono
  have hdecomp : ∀ p : Route × Route,
      B (leaf p.1) (leaf p.2) =
        ∑ u : ι, ∑ v : ι,
          ((leaf ⁻¹' {u}) ×ˢ (leaf ⁻¹' {v})).indicator (fun _ => B u v) p := by
    intro p
    rw [Finset.sum_eq_single (leaf p.1)]
    · rw [Finset.sum_eq_single (leaf p.2)]
      · simp
      · intro v _ hv
        have hnot : p ∉ (leaf ⁻¹' {leaf p.1}) ×ˢ (leaf ⁻¹' {v}) := by
          simp [Ne.symm hv]
        rw [Set.indicator_of_notMem hnot]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro u _ hu
      refine Finset.sum_eq_zero fun v _ => ?_
      have hnot : p ∉ (leaf ⁻¹' {u}) ×ˢ (leaf ⁻¹' {v}) := by
        simp [Ne.symm hu]
      rw [Set.indicator_of_notMem hnot]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hmeas_cell : ∀ u v : ι, MeasurableSet ((leaf ⁻¹' {u}) ×ˢ (leaf ⁻¹' {v})) := fun u v =>
    (hleaf (measurableSet_singleton u)).prod (hleaf (measurableSet_singleton v))
  have hmeas_ind : ∀ u v : ι,
      Measurable (((leaf ⁻¹' {u}) ×ˢ (leaf ⁻¹' {v})).indicator (fun _ : Route × Route => B u v)) :=
    fun u v => measurable_const.indicator (hmeas_cell u v)
  have heval :
      (∫⁻ p : Route × Route, B (leaf p.1) (leaf p.2) ∂(μ.prod μ)) =
        ∑ u : ι, ∑ v : ι, μ (leaf ⁻¹' {u}) * μ (leaf ⁻¹' {v}) * B u v := by
    simp_rw [hdecomp]
    rw [lintegral_finsetSum _ fun u _ => Finset.measurable_sum _ fun v _ => hmeas_ind u v]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [lintegral_finsetSum _ fun v _ => hmeas_ind u v]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [lintegral_indicator_const (hmeas_cell u v), Measure.prod_prod]
    ring
  rw [heval]

/-- The pushed-forward leaf weights form a probability distribution on `ι`. -/
lemma sum_pushforward_eq_one {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [DiscreteMeasurableSpace ι]
    (leaf : Route → ι) (hleaf : Measurable leaf)
    (μ : Measure Route) [IsProbabilityMeasure μ] :
    (∑ u : ι, μ (leaf ⁻¹' {u})) = 1 := by
  have hunion : (⋃ u ∈ (Finset.univ : Finset ι), leaf ⁻¹' {u}) = Set.univ := by
    ext s; simp
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset ι) (fun u : ι => leaf ⁻¹' {u}) := by
    intro u _ v _ huv
    exact Set.disjoint_left.mpr fun s hu hv => huv (hu.symm.trans hv)
  have hm := measure_biUnion_finset (μ := μ) hdisj (fun u _ => hleaf (measurableSet_singleton u))
  rw [hunion, measure_univ] at hm
  exact hm.symm

/-- **Discrete Prefix-Tree Pushforward Lemma:**
For any complete prefix-free binary tree `t : PrefixTree` and any matrix
`B : t.Leaf → t.Leaf → ℝ≥0∞` that lower-bounds `gridOrientationMean` for all infinite binary
walks landing in leaves `(u, v)`, every probability measure `μ` on `Route` satisfies
`∑ u, ∑ v, p u * p v * B u v ≤ expectedTime μ` with `∑ u, p u = 1`. -/
theorem expectedTime_ge_tree_sum (t : PrefixTree)
    (B : PrefixTree.Leaf t → PrefixTree.Leaf t → ℝ≥0∞)
    (hB : ∀ w₁ w₂ : ℕ → Bool,
      B (t.classify w₁) (t.classify w₂) ≤ gridOrientationMean (walkOfBits w₁) (walkOfBits w₂))
    (μ : Measure Route) [IsProbabilityMeasure μ] :
    let _ : MeasurableSpace (PrefixTree.Leaf t) := ⊤
    let leaf : Route → PrefixTree.Leaf t := fun s => t.classify (gridBits s)
    (∑ u : PrefixTree.Leaf t, ∑ v : PrefixTree.Leaf t,
      μ (leaf ⁻¹' {u}) * μ (leaf ⁻¹' {v}) * B u v) ≤ expectedTime μ := by
  let _ : MeasurableSpace (PrefixTree.Leaf t) := ⊤
  have _ : DiscreteMeasurableSpace (PrefixTree.Leaf t) := ⟨fun _ => trivial⟩
  refine expectedTime_ge_finite_quad (fun s => t.classify (gridBits s))
    (t.measurable_classifyAt 0) B (fun f g => ?_) μ
  have h1 := hB (gridBits f) (gridBits g)
  have hf : walkOfBits (gridBits f) = gridStep f := funext fun k => (gridStep_eq_walkOfBits f k).symm
  have hg : walkOfBits (gridBits g) = gridStep g := funext fun k => (gridStep_eq_walkOfBits g k).symm
  rw [hf, hg] at h1
  exact h1.trans (gridOrientationMean_le_orientationMean f g)

/-- **Master Prefix-Tree Lower-Bound Reduction for `rendezvousValue`:**
To prove `c ≤ rendezvousValue`, it suffices to exhibit any complete prefix-free binary tree
`t : PrefixTree` and lower-bound matrix `B : t.Leaf → t.Leaf → ℝ≥0∞` whose quadratic form over
the probability simplex is at least `c`. -/
theorem rendezvousValue_ge_of_tree_bound (t : PrefixTree)
    (B : PrefixTree.Leaf t → PrefixTree.Leaf t → ℝ≥0∞)
    (hB : ∀ w₁ w₂ : ℕ → Bool,
      B (t.classify w₁) (t.classify w₂) ≤ gridOrientationMean (walkOfBits w₁) (walkOfBits w₂))
    (c : ℝ≥0∞)
    (hquad : ∀ p : PrefixTree.Leaf t → ℝ≥0∞, (∑ u, p u) = 1 →
      c ≤ ∑ u, ∑ v, p u * p v * B u v) :
    c ≤ rendezvousValue := by
  let _ : MeasurableSpace (PrefixTree.Leaf t) := ⊤
  have _ : DiscreteMeasurableSpace (PrefixTree.Leaf t) := ⟨fun _ => trivial⟩
  refine le_iInf fun ⟨μ, hμ⟩ => ?_
  have _ : IsProbabilityMeasure μ := hμ
  let leaf : Route → PrefixTree.Leaf t := fun s => t.classify (gridBits s)
  have hsum : (∑ u : PrefixTree.Leaf t, μ (leaf ⁻¹' {u})) = 1 :=
    sum_pushforward_eq_one leaf (t.measurable_classifyAt 0) μ
  exact (hquad (fun u => μ (leaf ⁻¹' {u})) hsum).trans (expectedTime_ge_tree_sum t B hB μ)

/-- **Uniform Depth-`n` Prefix Lower-Bound Reduction for `rendezvousValue`:**
Special case indexed directly by `Fin n → Bool`. -/
theorem rendezvousValue_ge_of_prefix_bound (n : ℕ)
    (B : (Fin n → Bool) → (Fin n → Bool) → ℝ≥0∞)
    (hB : ∀ w₁ w₂ : ℕ → Bool,
      B (fun i : Fin n => w₁ i.val) (fun i : Fin n => w₂ i.val) ≤
        gridOrientationMean (walkOfBits w₁) (walkOfBits w₂))
    (c : ℝ≥0∞)
    (hquad : ∀ p : (Fin n → Bool) → ℝ≥0∞, (∑ u, p u) = 1 →
      c ≤ ∑ u, ∑ v, p u * p v * B u v) :
    c ≤ rendezvousValue := by
  refine le_iInf fun ⟨μ, hμ⟩ => ?_
  have _ : IsProbabilityMeasure μ := hμ
  have hsum : (∑ u : Fin n → Bool, μ (gridPrefix n ⁻¹' {u})) = 1 :=
    sum_pushforward_eq_one (gridPrefix n) (measurable_gridPrefix n) μ
  refine (hquad (fun u => μ (gridPrefix n ⁻¹' {u})) hsum).trans ?_
  refine expectedTime_ge_finite_quad (gridPrefix n) (measurable_gridPrefix n) B (fun f g => ?_) μ
  have h1 := hB (gridBits f) (gridBits g)
  have hf : walkOfBits (gridBits f) = gridStep f := funext fun k => (gridStep_eq_walkOfBits f k).symm
  have hg : walkOfBits (gridBits g) = gridStep g := funext fun k => (gridStep_eq_walkOfBits g k).symm
  rw [hf, hg] at h1
  exact h1.trans (gridOrientationMean_le_orientationMean f g)

end OMA.RendezvousGridReduction
