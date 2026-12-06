import RenormalisationCLT.Pesin.Maldonado.Proofs.SRBDensityRiemannianArea
import Mathlib.MeasureTheory.Measure.OpenPos

/-! Haar positivity in parameters gives positive volume of local unstable cuts. -/

open Bundle Filter Function Manifold MeasureTheory Metric Set
open scoped ContDiff Manifold ENNReal MeasureTheory Topology

namespace RenormalisationCLT.Pesin.Maldonado.SRBDensityAux

variable {E P : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup P] [InnerProductSpace ℝ P] [FiniteDimensional ℝ P]
  [MeasurableSpace P] [BorelSpace P]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
  [MeasurableSpace M] [BorelSpace M]

/-- A set containing a neighborhood in the parameters of an immersive
unstable plaque has positive leaf volume. -/
theorem hausdorffMeasure_pos_of_preimage_mem_nhds
    {f : P → M} {U : Set P} (hU : IsOpen U) (hf : ContMDiffOn 𝓘(ℝ, P) I 1 f U)
    (hInj : InjOn f U) (hImm : ∀ x ∈ U, Injective (plaqueTangentMap I f x))
    {x : P} (hx : x ∈ U) {S : Set M} (hS : f ⁻¹' S ∈ 𝓝 x) :
    0 < (μH[(Module.finrank ℝ P : ℝ)] : Measure M) S := by
  classical
  obtain ⟨r, hr, hSub⟩ := Metric.mem_nhds_iff.mp (inter_mem (hU.mem_nhds hx) hS)
  let B := ball x r
  have hBU : B ⊆ U := hSub.trans inter_subset_left
  have hBS : f '' B ⊆ S := image_subset_iff.mpr (hSub.trans inter_subset_right)
  refine lt_of_lt_of_le ?_ (measure_mono hBS)
  rw [hausdorffMeasure_image_eq_lintegral_plaqueAreaJacobian I hU hf hInj hImm B hBU
    isOpen_ball.measurableSet]
  let m := (μH[(Module.finrank ℝ P : ℝ)] : Measure P)
  let J : P → ℝ≥0∞ := fun p => ENNReal.ofReal (plaqueAreaJacobian I f p)
  have hJ : Measurable (B.piecewise J 0) :=
    (ENNReal.continuous_ofReal.comp_continuousOn
      ((continuousOn_plaqueAreaJacobian I hU hf).mono hBU)).measurable_piecewise
      continuous_const.continuousOn isOpen_ball.measurableSet
  have hEq : B.indicator J = B.piecewise J 0 := rfl
  rw [← lintegral_indicator isOpen_ball.measurableSet, hEq, lintegral_pos_iff_support hJ]
  apply lt_of_lt_of_le ?_ (measure_mono (s := B) ?_)
  · exact isOpen_ball.measure_pos m ⟨x, mem_ball_self hr⟩
  · intro p hp
    have hPos := ENNReal.ofReal_pos.mpr (plaqueAreaJacobian_pos I (hImm p (hBU hp)))
    simpa only [mem_support, piecewise_eq_of_mem B J 0 hp] using hPos.ne'

end RenormalisationCLT.Pesin.Maldonado.SRBDensityAux
