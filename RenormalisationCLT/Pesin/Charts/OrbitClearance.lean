import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Analysis.SpecialFunctions.Exp

/-! Close points follow the same chart itinerary up to a time set by clearance. -/

open Set

namespace RenormalisationCLT.PesinCharts

variable {X : Type*} [PseudoMetricSpace X] {J : Type*}

/-- A tempered one-step upper bound iterates along a regular orbit segment. -/
theorem tempered_comparison_iterate_le {Y : Type*} (T : Y → Y) {R : Set Y} (hR : MapsTo T R R)
    {K : Y → ℝ} {σ : ℝ} (hK : ∀ x ∈ R, K (T x) ≤ Real.exp σ * K x)
    {x : Y} (hx : x ∈ R) (j : ℕ) : K (T^[j] x) ≤ Real.exp (σ * j) * K x := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', Nat.cast_succ, mul_add, mul_one, Real.exp_add, mul_comm _ (Real.exp σ)]
    exact (hK _ (hR.iterate j hx)).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le)

/-- If chart selection is locally constant up to its clearance, the itinerary for two
close points agrees for every step up to the specified time. Apply also to the inverse
dynamics to compare two-sided itineraries. -/
theorem same_chart_itinerary (T : X → X) {R : Set X} (hR : MapsTo T R R)
    {L : NNReal} (hL : 1 ≤ L) (hLip : LipschitzWith L T)
    (pick : X → J) {clearance K : X → ℝ} {σ K₀ : ℝ} (hσ : 0 ≤ σ)
    (hK : ∀ x ∈ R, K (T x) ≤ Real.exp σ * K x)
    (hKpos : ∀ x ∈ R, 0 < K x) (hclear : ∀ x ∈ R, (K x)⁻¹ ≤ clearance x)
    (hpick : ∀ x y, dist y x < clearance x → pick y = pick x)
    {x y : X} (hx : x ∈ R) (hxK : K x ≤ K₀) (n : ℕ)
    (hclose : (L : ℝ) ^ n * Real.exp (σ * n) * K₀ * dist y x < 1) :
    ∀ j ≤ n, pick (T^[j] y) = pick (T^[j] x) := by
  intro j hj
  have hxj := hR.iterate j hx
  apply hpick
  apply lt_of_lt_of_le _ (hclear _ hxj)
  rw [← one_div, lt_div_iff₀ (hKpos _ hxj), mul_comm]
  have hd : dist (T^[j] y) (T^[j] x) ≤ (L : ℝ) ^ j * dist y x := by
    simpa only [NNReal.coe_pow] using (hLip.iterate j).dist_le_mul y x
  have hLp : (L : ℝ) ^ j ≤ (L : ℝ) ^ n :=
    pow_le_pow_right₀ (by exact_mod_cast hL) hj
  have hEx : Real.exp (σ * j) ≤ Real.exp (σ * n) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast hj) hσ)
  have hK₀ : 0 ≤ K₀ := (hKpos _ hx).le.trans hxK
  have hKj : K (T^[j] x) ≤ Real.exp (σ * n) * K₀ :=
    (tempered_comparison_iterate_le T hR hK hx j).trans
      (mul_le_mul hEx hxK (hKpos _ hx).le (Real.exp_pos _).le)
  have hd' := hd.trans (mul_le_mul_of_nonneg_right hLp dist_nonneg)
  calc
    K (T^[j] x) * dist (T^[j] y) (T^[j] x) ≤
        (Real.exp (σ * n) * K₀) * ((L : ℝ) ^ n * dist y x) :=
      mul_le_mul hKj hd' dist_nonneg (mul_nonneg (Real.exp_pos _).le hK₀)
    _ < 1 := by
      convert hclose using 1
      ring

end RenormalisationCLT.PesinCharts
