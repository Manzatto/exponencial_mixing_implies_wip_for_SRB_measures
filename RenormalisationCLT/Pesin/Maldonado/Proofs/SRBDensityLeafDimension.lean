import RenormalisationCLT.Pesin.Maldonado.Proofs.SRBDensityRiemannianArea
import RenormalisationCLT.Pesin.Defs.Unstable
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-! Unstable leaf volume is independent of the injective immersion used to parametrize it. -/

open Set Metric MeasureTheory Filter Manifold Bundle
open scoped ENNReal NNReal ContDiff Manifold MeasureTheory

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado.SRBDensityAux

variable {E P : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup P] [InnerProductSpace ℝ P] [FiniteDimensional ℝ P]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace P] [BorelSpace P]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [MeasurableSpace M] [BorelSpace M]

/-- The Hausdorff dimension of the image of an injective immersion is the
dimension of the Euclidean parameter space. -/
theorem dimH_range_of_injective_immersion {f : P → M} (hF : ContMDiff 𝓘(ℝ, P) I 1 f)
    (hInj : Function.Injective f) (hD : ∀ x, Function.Injective (plaqueTangentMap I f x)) :
    dimH (range f) = Module.finrank ℝ P := by
  let d := Module.finrank ℝ P
  let m := (μH[(d : ℝ)] : Measure P)
  let J (x : P) := ENNReal.ofReal (plaqueAreaJacobian I f x)
  have hJ : Continuous J := ENNReal.continuous_ofReal.comp
    (continuousOn_univ.mp (continuousOn_plaqueAreaJacobian I isOpen_univ hF.contMDiffOn))
  have hArea (S : Set P) (hS : MeasurableSet S) :
      μH[(d : ℝ)] (f '' S) = ∫⁻ x in S, J x ∂m :=
    hausdorffMeasure_image_eq_lintegral_plaqueAreaJacobian I isOpen_univ
      hF.contMDiffOn hInj.injOn (fun x _ => hD x) S (subset_univ _) hS
  have hPos : μH[(d : ℝ)] (range f) ≠ 0 := by
    rw [← image_univ, hArea _ MeasurableSet.univ, Measure.restrict_univ]
    intro hZero
    have hAE := (lintegral_eq_zero_iff hJ.measurable).mp hZero
    have hFalse : ∀ᵐ x ∂m, False := hAE.mono fun x hx =>
      (ENNReal.ofReal_pos.mpr (plaqueAreaJacobian_pos I (hD x))).ne' hx
    have hNull : m univ = 0 := by simpa using ae_iff.mp hFalse
    exact (measure_ball_pos m (0 : P) zero_lt_one).ne'
      (measure_mono_null (subset_univ (ball (0 : P) 1)) hNull)
  have hFin (n : ℕ) : μH[(d : ℝ)] (f '' closedBall 0 (n : ℝ)) ≠ ⊤ := by
    let S := closedBall (0 : P) (n : ℝ)
    have hBdd : BddAbove (plaqueAreaJacobian I f '' S) :=
      (isCompact_closedBall _ _).bddAbove_image
        ((continuousOn_plaqueAreaJacobian I isOpen_univ hF.contMDiffOn).mono (subset_univ S))
    obtain ⟨K, hK⟩ := hBdd
    rw [hArea S isClosed_closedBall.measurableSet]
    have hM : m S ≠ ⊤ := (measure_closedBall_lt_top (μ := m) (x := (0 : P)) (r := (n : ℝ))).ne
    have hKM : ENNReal.ofReal K * m S ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hM
    refine ne_top_of_le_ne_top hKM ?_
    rw [← setLIntegral_const]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ := m)
      (show MeasurableSet S from isClosed_closedBall.measurableSet)] with x hx
    exact ENNReal.ofReal_le_ofReal (hK (mem_image_of_mem _ hx))
  apply le_antisymm
  · have hCover : range f = ⋃ n : ℕ, f '' closedBall (0 : P) (n : ℝ) := by
      rw [← image_iUnion, Metric.iUnion_closedBall_nat, image_univ]
    rw [hCover, dimH_iUnion]
    refine iSup_le fun n => ?_
    simpa only [NNReal.coe_natCast, ENNReal.coe_natCast, d] using
      dimH_le_of_hausdorffMeasure_ne_top (d := (d : ℝ≥0)) (by exact hFin n)
  · simpa only [NNReal.coe_natCast, ENNReal.coe_natCast, d] using
      le_dimH_of_hausdorffMeasure_ne_zero (d := (d : ℝ≥0)) (by exact hPos)

/-- Two parametrizations with the same unstable set induce the same volume.
The dimension follows from the immersions. -/
theorem immersedLeaf_volume_eq_of_range_eq {β β' : ℝ}
    (L : ImmersedLeaf I M β) (L' : ImmersedLeaf I M β')
    (hRange : range L.param = range L'.param) : L.volume = L'.volume := by
  have hDim (β : ℝ) (A : ImmersedLeaf I M β) : dimH (range A.param) = A.dim := by
    have hD (x) : Function.Injective (plaqueTangentMap I A.param x) :=
      (A.immersion x).comp (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm.injective
    simpa only [finrank_euclideanSpace, Fintype.card_fin] using
      dimH_range_of_injective_immersion A.holder.1 A.injective hD
  have he : L.dim = L'.dim := by
    have h := (hDim β L).symm.trans (hRange ▸ hDim β' L')
    exact_mod_cast h
  unfold ImmersedLeaf.volume
  rw [hRange, he]

end RenormalisationCLT.Pesin.Maldonado.SRBDensityAux
