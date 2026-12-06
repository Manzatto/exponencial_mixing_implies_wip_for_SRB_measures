import RenormalisationCLT.Pesin.Unstable.LeafMetric

/-! Reparametrizing the intrinsic metric of a transverse immersion. -/

open Set Topology Manifold MeasureTheory Bundle
open scoped ContDiff ENNReal

noncomputable section

namespace RenormalisationCLT.Pesin

variable {F G E : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- A smooth reparametrization takes admissible paths to paths of the same length. -/
theorem pullEDist_le_of_contMDiff_reparam (f : G → M) {g : F → G}
    (hg : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, G) 1 g) (a b : F) :
    pullEDist I f (g a) (g b) ≤ pullEDist I (f ∘ g) a b := by
  rw [pullEDist]
  refine le_iInf fun γ => le_iInf fun hγ => ?_
  let γ' := γ.map hg.continuous
  have hγ' : CMDiff 1 γ' := hg.comp hγ
  apply iInf_le_of_le γ'
  exact iInf_le _ hγ'

/-- A smooth coordinate equivalence preserves the intrinsic distance of the
transverse immersion, even when the affine frame is far from isometric. -/
theorem pullEDist_comp_smooth_equiv (f : G → M) (e : F ≃ₜ G)
    (he : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, G) 1 e)
    (he' : ContMDiff 𝓘(ℝ, G) 𝓘(ℝ, F) 1 e.symm) (a b : F) :
    pullEDist I (f ∘ e) a b = pullEDist I f (e a) (e b) := by
  apply le_antisymm _ (pullEDist_le_of_contMDiff_reparam (I := I) f he a b)
  have h := pullEDist_le_of_contMDiff_reparam (I := I) (f ∘ e) he' (e a) (e b)
  rw [e.symm_apply_apply, e.symm_apply_apply] at h
  simpa only [Function.comp_assoc, e.self_comp_symm, Function.comp_id] using h

end RenormalisationCLT.Pesin
