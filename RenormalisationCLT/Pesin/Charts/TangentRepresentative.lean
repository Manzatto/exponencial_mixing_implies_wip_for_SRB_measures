import RenormalisationCLT.Pesin.Unstable.ChartsTransition
import RenormalisationCLT.Pesin.Charts.CollaredAtlas

/-! Identification of the derivative cocycle with derivatives in the selected charts. -/

open Bundle Set Metric
open scoped Bundle ContDiff Manifold

noncomputable section

namespace RenormalisationCLT.PesinUnstable.Charts

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

set_option backward.isDefEq.respectTransparency false in
/-- In fixed charts at both endpoints, the derivative of the representative is the
manifold derivative conjugated by the corresponding tangent trivializations. -/
theorem fderiv_chartRep_eq_trivialization {T : M → M} (hT : ContMDiff I I 1 T) {c c' x : M}
    (hx : x ∈ (extChartAt I c).source) (hTx : T x ∈ (extChartAt I c').source) :
    fderiv ℝ (chartRep I T c c') (extChartAt I c x) =
      ((trivializationAt E (TangentSpace I) c').continuousLinearMapAt ℝ (T x)).comp
        ((mfderiv I I T x).comp ((trivializationAt E (TangentSpace I) c).symmL ℝ x)) := by
  have hx' : x ∈ (chartAt H c).source := by simpa only [extChartAt_source] using hx
  have hTx' : T x ∈ (chartAt H c').source := by simpa only [extChartAt_source] using hTx
  have hDiff := (hT.contMDiffAt (x := x)).mdifferentiableAt (by norm_num)
  rw [fderiv_chartRep_eq hT hx hTx,
    TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hTx',
    TangentBundle.symmL_trivializationAt_eq_core hx',
    tangentBundleCore_coordChange_achart, tangentBundleCore_coordChange_achart,
    mfderiv, ite_eq_left hDiff, I.range_eq_univ]
  simp only [fderivWithin_univ]
  rfl

end RenormalisationCLT.PesinUnstable.Charts


namespace RenormalisationCLT.Pesin.CollaredTangentAtlas

open PesinUnstable.Charts

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [MeasurableSpace M]
  {μ : MeasureTheory.Measure M} (C : CollaredTangentAtlas I μ)

omit [I.Boundaryless] in
/-- Every point lies in the domain of its selected chart. -/
theorem mem_chart_source (x : M) : x ∈ (extChartAt I (C.centre (C.pick x))).source :=
  C.closedBall_subset_source (C.pick x)
    ((ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (C.inner_lt_outer _).le))
      (C.pick_mem x))

/-- The derivative in the two selected charts is the tangent cocycle of the atlas. -/
theorem derivative_eq_fderiv_chartRep {T : M → M} (hT : ContMDiff I I 1 T) (x : M) :
    C.coordinates.derivative T x =
      fderiv ℝ (chartRep I T (C.centre (C.pick x)) (C.centre (C.pick (T x))))
        (extChartAt I (C.centre (C.pick x)) x) := by
  have hx := C.mem_chart_source x
  have hTx := C.mem_chart_source (T x)
  have hx' : x ∈ (chartAt H (C.centre (C.pick x))).source := by simpa only [extChartAt_source] using hx
  have hxBase : x ∈ (trivializationAt E (TangentSpace I) (C.centre (C.pick x))).baseSet := by
    rwa [TangentBundle.trivializationAt_baseSet]
  let e := (trivializationAt E (TangentSpace I) (C.centre (C.pick x))).continuousLinearEquivAt ℝ x hxBase
  have he : C.coordinates.equiv x = e := by
    ext v
    have hm : (C.coordinates.equiv x : TangentSpace I x →L[ℝ] E) =
        (e : TangentSpace I x →L[ℝ] E) := by
      rw [C.coordinates_eq, Trivialization.coe_continuousLinearEquivAt_eq']
    exact congrArg (fun F : TangentSpace I x →L[ℝ] E => F v) hm
  rw [fderiv_chartRep_eq_trivialization hT hx hTx, BorelTangentCoordinates.derivative, C.coordinates_eq, he]
  rw [Trivialization.symm_continuousLinearEquivAt_eq' _ hxBase]

end RenormalisationCLT.Pesin.CollaredTangentAtlas
