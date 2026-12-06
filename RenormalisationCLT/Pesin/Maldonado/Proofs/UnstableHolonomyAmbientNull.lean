import RenormalisationCLT.Pesin.Maldonado.Proofs.GoodBoxesAmbientVolume
import RenormalisationCLT.Pesin.Unstable.AffineChartSmooth
import Mathlib.Analysis.Normed.Lp.MeasurableSpace

/-! Transporting coordinate-volume null sets to Riemannian-volume null sets. -/

open Set MeasureTheory MeasureTheory.Measure Metric Manifold Bundle
open scoped ContDiff Manifold

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado

open SRBDensityAux PesinUnstable.Charts

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
  {du ds : ℕ}

/-- Any coordinate Lebesgue null set in an affine chart has zero
top-dimensional Riemannian volume. -/
theorem hausdorffMeasure_affineChart_image_eq_zero_of_prod_volume_null
    (c x : M) (L : Coord du ds ≃L[ℝ] E) {S : Set (Coord du ds)}
    (hS : MeasurableSet S) (hSrc : S ⊆ (affineChart I c x L).source)
    (hNull : ((volume : Measure (Eu du)).prod (volume : Measure (Eu ds))) S = 0) :
    μH[(Module.finrank ℝ E : ℝ)] ((affineChart I c x L) '' S) = 0 := by
  let P := WithLp 2 (Coord du ds)
  let L₀ : P ≃L[ℝ] Coord du ds := WithLp.prodContinuousLinearEquiv 2 ℝ (Eu du) (Eu ds)
  let e := affineChart I c x L
  let f : P → M := e ∘ L₀
  let μ₀ : Measure P := μH[(Module.finrank ℝ P : ℝ)]
  let ν : Measure (Coord du ds) := (volume : Measure (Eu du)).prod (volume : Measure (Eu ds))
  let U := L₀ ⁻¹' e.source
  let L' := L₀.trans L
  have hDim : Module.finrank ℝ P = Module.finrank ℝ E := L'.toLinearEquiv.finrank_eq
  have hf : f = affineChart I c x L' := rfl
  have hSrc' (p : P) (hp : p ∈ U) : p ∈ (affineChart I c x L').source :=
    (mem_affineChart_source I).mpr ((mem_affineChart_source I).mp hp)
  have hU : IsOpen U := e.open_source.preimage L₀.continuous
  have hF : ContMDiffOn 𝓘(ℝ, P) I 1 f U := by
    rw [hf]
    exact fun p hp => ((contMDiffAt_affineChart (hSrc' p hp)).of_le (by simp)).contMDiffWithinAt
  have hInj : InjOn f U := fun _ hp _ hq he => L₀.injective (e.injOn hp hq he)
  have hD : ∀ p ∈ U, Function.Injective (plaqueTangentMap I f p) := by
    rw [hf]
    exact fun p hp => (injective_mfderiv_affineChart (hSrc' p hp)).comp
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm.injective
  have hPre : MeasurableSet (L₀ ⁻¹' S) := L₀.continuous.measurable hS
  have hArea := hausdorffMeasure_image_eq_lintegral_plaqueAreaJacobian I hU hF hInj hD
    (L₀ ⁻¹' S) (preimage_mono hSrc) hPre
  have hImage : f '' (L₀ ⁻¹' S) = e '' S := by
    rw [show f = e ∘ L₀ from rfl, image_comp, image_preimage_eq _ L₀.surjective]
  have hZ : μ₀ (L₀ ⁻¹' S) = 0 := by
    rw [← Measure.map_apply L₀.continuous.measurable hS,
      Measure.isAddLeftInvariant_eq_smul (μ₀.map L₀) ν, _root_.smul_apply]
    change _ * ν S = 0
    rw [hNull, mul_zero]
  rw [← hDim, ← hImage, hArea]
  rw [Measure.restrict_eq_zero.mpr hZ, lintegral_zero_measure]

end RenormalisationCLT.Pesin.Maldonado
