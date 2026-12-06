import RenormalisationCLT.Pesin.Unstable.AffineCoordinates

/-! Smoothness and regular differential of an affine manifold chart. -/

open Set Filter Topology Manifold
open scoped ContDiff Manifold

noncomputable section

namespace RenormalisationCLT.PesinUnstable.Charts

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The affine rescaling of an ordinary chart is smooth on its domain. -/
theorem contMDiffAt_affineChart {c x : M} {L : V ≃L[ℝ] E} {v : V}
    (hv : v ∈ (affineChart I c x L).source) :
    ContMDiffAt 𝓘(ℝ, V) I ∞ (affineChart I c x L) v := by
  have htarget := (mem_affineChart_source I).mp hv
  have h₁ : ContMDiffAt 𝓘(ℝ, E) I ∞ (extChartAt I c).symm (L v + extChartAt I c x) :=
    (contMDiffOn_extChartAt_symm c).contMDiffAt ((isOpen_extChartAt_target c).mem_nhds htarget)
  have h₂ : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, E) ∞ (fun w => L w + extChartAt I c x) v :=
    contMDiffAt_iff_contDiffAt.mpr (L.contDiff.contDiffAt.add contDiffAt_const)
  change ContMDiffAt 𝓘(ℝ, V) I ∞
    ((extChartAt I c).symm ∘ (fun w => L w + extChartAt I c x)) v
  exact h₁.comp v h₂

/-- The inverse affine chart is smooth on its target. -/
theorem contMDiffAt_symm_affineChart {c x y : M} {L : V ≃L[ℝ] E}
    (hy : y ∈ (affineChart I c x L).target) :
    ContMDiffAt I 𝓘(ℝ, V) ∞ (affineChart I c x L).symm y := by
  have hsrc : y ∈ (extChartAt I c).source := by
    have h := (affineChart I c x L).map_target hy
    rw [← (affineChart I c x L).right_inv hy, affineChart_apply]
    exact (extChartAt I c).map_target ((mem_affineChart_source I).mp h)
  have hC : ContMDiffAt I 𝓘(ℝ, E) ∞ (extChartAt I c) y := by
    apply contMDiffOn_extChartAt.contMDiffAt
    rw [← extChartAt_source I c]
    exact (isOpen_extChartAt_source c).mem_nhds hsrc
  have hF : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, V) ∞
      (fun w => L.symm (w - extChartAt I c x)) (extChartAt I c y) :=
    contMDiffAt_iff_contDiffAt.mpr
      (L.symm.contDiff.contDiffAt.comp _ (contDiffAt_id.sub contDiffAt_const))
  have hEq : (⇑(affineChart I c x L).symm) =
      (fun w => L.symm (w - extChartAt I c x)) ∘ extChartAt I c := funext fun _ =>
    affineChart_symm_apply I c x _ L
  rw [hEq]
  exact hF.comp y hC

/-- The differential of an affine chart is injective throughout its domain. -/
theorem injective_mfderiv_affineChart {c x : M} {L : V ≃L[ℝ] E} {v : V}
    (hv : v ∈ (affineChart I c x L).source) :
    Function.Injective (mfderiv 𝓘(ℝ, V) I (affineChart I c x L) v) := by
  let φ := affineChart I c x L
  have hEq : φ.symm ∘ φ =ᶠ[𝓝 v] (id : V → V) :=
    Filter.eventuallyEq_of_mem (φ.open_source.mem_nhds hv) (fun _ => φ.left_inv)
  have hd := (contMDiffAt_affineChart hv).mdifferentiableAt (by simp)
  have hi := (contMDiffAt_symm_affineChart (φ.map_source hv)).mdifferentiableAt (by simp)
  have h := mfderiv_comp v hi hd
  rw [hEq.mfderiv_eq, mfderiv_id] at h
  have hl : Function.LeftInverse (mfderiv I 𝓘(ℝ, V) φ.symm (φ v)) (mfderiv 𝓘(ℝ, V) I φ v) :=
    fun z => congrArg (fun L : TangentSpace 𝓘(ℝ, V) v →L[ℝ] TangentSpace 𝓘(ℝ, V) v => L z) h.symm
  exact hl.injective

end RenormalisationCLT.PesinUnstable.Charts
