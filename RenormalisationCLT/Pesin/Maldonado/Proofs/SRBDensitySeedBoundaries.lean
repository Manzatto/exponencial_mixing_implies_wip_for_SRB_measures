import RenormalisationCLT.Manifold.ThinBoundaries
import RenormalisationCLT.Pesin.Maldonado.Proofs.SRBDensityPartition

/-! Tempered boundary clearances for a measurable choice of a local chart. -/

open Filter Function Metric MeasureTheory Set
open scoped ENNReal

namespace RenormalisationCLT.Pesin.Maldonado.SRBDensityAux

variable {X : Type*} [MeasurableSpace X]

/-- A linear upper bound on the mass of the small values of a clearance
guarantees a tempered positive lower bound along almost every orbit. -/
theorem ae_exists_tempered_radius_of_linear_margin {T : X → X} {μ : Measure X}
    (hT : MeasurePreserving T μ μ) {w : X → ℝ} (hw : Measurable w)
    {K δ : ℝ} (hK : 0 ≤ K) (hδ : 0 < δ)
    (hMass : ∀ t > 0, μ {x | w x < t} ≤ ENNReal.ofReal (K * t)) :
    ∀ᵐ x ∂μ, ∃ a > 0, ∀ n : ℕ, a * Real.exp (-δ * n) ≤ w (T^[n] x) := by
  have hSummable : Summable (fun n : ℕ => K * Real.exp (-δ * n)) := by
    simpa only [mul_comm (-δ)] using
      (Real.summable_exp_nat_mul_iff.mpr (neg_neg_of_pos hδ)).mul_left K
  have hBound : (∑' n : ℕ, μ {x | w x < Real.exp (-δ * n)}) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := ENNReal.ofReal (∑' n : ℕ, K * Real.exp (-δ * n)))
      ENNReal.ofReal_ne_top ?_
    rw [ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg hK (Real.exp_pos _).le) hSummable]
    exact tsum_le_tsum fun n => hMass _ (Real.exp_pos _)
  have hPos : ∀ᵐ x ∂μ, 0 < w x := by
    rw [ae_iff]
    by_contra hne
    have hSub (n : ℕ) : {x | ¬0 < w x} ⊆ {x | w x < Real.exp (-δ * n)} :=
      fun x hx => (le_of_not_gt hx).trans_lt (Real.exp_pos _)
    exact hBound (top_unique (by
      rw [← ENNReal.tsum_const_eq_top_of_ne_zero (α := ℕ) hne]
      exact tsum_le_tsum (fun n => measure_mono (hSub n))))
  exact Pesin.MeasurablePartition.ae_exists_tempered_radius_of_summable_small_radius hT hw hPos hBound

/-- In a finite ball cover, choose a measurable chart selector that is constant
on balls of tempered radii along almost every orbit. -/
theorem exists_ball_cover_selection_tempered [MetricSpace X] [BorelSpace X]
    {T : X → X} {μ : Measure X} [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ)
    {ι : Type*} [Fintype ι] [Nonempty ι] [LinearOrder ι] [MeasurableSpace ι]
    (c : ι → X) (lo hi : ι → ℝ) (hlo : ∀ i, lo i < hi i)
    (hcover : ∀ x : X, ∃ i, x ∈ ball (c i) (lo i)) :
    ∃ (r : ι → ℝ) (pick : X → ι), (∀ i, r i ∈ Ioo (lo i) (hi i)) ∧ Measurable pick ∧
      (∀ x, x ∈ ball (c (pick x)) (r (pick x))) ∧
      ∀ δ > 0, ∀ᵐ x ∂μ, ∃ a > 0, ∀ n : ℕ,
        ball (T^[n] x) (a * Real.exp (-δ * n)) ⊆ pick ⁻¹' {pick (T^[n] x)} := by
  obtain ⟨r, pick, w, K, hr, hPickM, hPick, hw, hK, hMass, hEq⟩ :=
    Manifold.exists_ball_cover_selection μ c lo hi hlo hcover
  refine ⟨r, pick, hr, hPickM, hPick, fun δ hδ => ?_⟩
  filter_upwards [ae_exists_tempered_radius_of_linear_margin hT hw hK hδ hMass] with x hx
  obtain ⟨a, ha, hRad⟩ := hx
  refine ⟨a, ha, fun n y hy => ?_⟩
  exact hEq _ _ (hy.trans_le (hRad n))

end RenormalisationCLT.Pesin.Maldonado.SRBDensityAux
