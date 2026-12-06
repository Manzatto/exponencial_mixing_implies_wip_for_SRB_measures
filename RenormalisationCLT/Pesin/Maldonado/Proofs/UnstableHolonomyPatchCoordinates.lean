import RenormalisationCLT.Pesin.UnstableHolonomyModelPatch
import RenormalisationCLT.Pesin.Maldonado.Basic

/-! Converting intrinsic source patches to small backward coordinates. -/

open Set Metric MeasureTheory Manifold Bundle
open scoped ContDiff ENNReal

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] {ds : ℕ}
  {p : Eu ds → M}

/-- The intrinsic source patch is inside the backward parameter ball of one
third of the normalization radius. -/
theorem norm_model_parameter_sub_le_of_intrinsic_close {e φ : Eu ds ≃ₜ Eu ds}
    {L : Eu ds ≃L[ℝ] Eu ds} {c x : Eu ds} {m t ρ : ℝ}
    (hm : 0 < m) (hSize : 24 * ρ ≤ m * t)
    (hRead : ∀ w, φ (e w) = L (w - c))
    (hL : ∀ w, m * ‖w‖ ≤ ‖L w‖)
    (hNorm : ∀ z, pullEDist I p (e c) z ≤ ENNReal.ofReal (4 * ρ) → ‖φ z‖ ≤ 8 * ρ)
    (hx : pullEDist I p (e c) x ≤ ENNReal.ofReal (4 * ρ)) :
    ‖e.symm x - c‖ ≤ t / 3 := by
  have h := hL (e.symm x - c)
  rw [← hRead, e.apply_symm_apply] at h
  apply (le_of_mul_le_mul_left · hm)
  calc
    _ ≤ ‖φ x‖ := h
    _ ≤ 8 * ρ := hNorm x hx
    _ ≤ _ := by nlinarith only [hSize]

/-- A small displacement of the true target in backward coordinates gives
a small displacement in the normalized source parameters. -/
theorem dist_normalized_source_le_of_stable_error {e φ : Eu ds ≃ₜ Eu ds}
    {L : Eu ds ≃L[ℝ] Eu ds} {c x y : Eu ds} {B : ℝ}
    (hRead : ∀ w, φ (e w) = L (w - c))
    (hL : ∀ w, ‖L w‖ ≤ B * ‖w‖) :
    dist (φ (e y)) (φ x) ≤ B * ‖y - e.symm x‖ := by
  have hX := hRead (e.symm x)
  rw [e.apply_symm_apply] at hX
  rw [hRead, hX, dist_eq_norm, ← map_sub, sub_sub_sub_cancel_right]
  exact hL _

end RenormalisationCLT.Pesin.Maldonado
