import RenormalisationCLT.Pesin.Charts.AtlasCocycle
import RenormalisationCLT.Pesin.Charts.LinearData
import RenormalisationCLT.Pesin.Unstable.AffineRepresentatives

/-! Identifying the local chart maps with the adapted linear dynamics at the centre. -/

open Bundle MeasureTheory Set Metric
open scoped ContDiff Manifold NNReal

noncomputable section

namespace RenormalisationCLT.PesinCharts

open Pesin PesinUnstable.Charts

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [MeasurableSpace M] [BorelSpace M]
  {T : M ≃ₘ^1⟮I, I⟯ M} {μ : Measure M} {d du ds : ℕ} {lam ε : ℝ}
  {C : CollaredTangentAtlas I μ} {J : E ≃L[ℝ] EuclideanSpace ℝ (Fin d)}
  (D : LyapunovLinearData T.toHomeomorph.toMeasurableEquiv μ
    (C.coordinates.matrixDerivative J T) lam ε du ds)

local notation "V" => EuclideanSpace ℝ (Fin du) × EuclideanSpace ℝ (Fin ds)

/-- The adapted frame expressed in the model space of the selected manifold chart. -/
def frameInChart (x : D.reg) : V ≃L[ℝ] E := (D.frame x).trans J.symm

/-- The affine Lyapunov chart at a regular point. Its source is the whole
translated and linearly rescaled domain of the selected manifold chart. -/
def adaptedChart (x : D.reg) : OpenPartialHomeomorph V M :=
  affineChart I (C.centre (C.pick x)) x (frameInChart D x)

theorem adaptedChart_zero (x : D.reg) : adaptedChart D x 0 = x :=
  affineChart_zero I _ (C.mem_chart_source x)

/-- The local expression of the diffeomorphism in the successive adapted charts. -/
def adaptedRep (x : D.reg) : V → V :=
  affineRep (I := I) T (C.centre (C.pick x)) (C.centre (C.pick (T x))) x (frameInChart D x)
    (frameInChart D ⟨T x, (D.apply_mem_reg_iff x).mpr x.property⟩)

theorem adaptedRep_zero (x : D.reg) : adaptedRep D x 0 = 0 :=
  affineRep_zero (C.mem_chart_source x)

/-- The derivative at the centre of the adapted chart is the block-diagonal
one-step map supplied by the Lyapunov norms. -/
theorem hasFDerivAt_adaptedRep_zero (x : D.reg) :
    HasFDerivAt (adaptedRep D x) (D.step x : V →L[ℝ] V) 0 := by
  let c := C.centre (C.pick x)
  let c' := C.centre (C.pick (T x))
  let x' : D.reg := ⟨T x, (D.apply_mem_reg_iff x).mpr x.property⟩
  have hx : extChartAt I c x ∈ chartDom I T c c' := by
    refine ⟨(extChartAt I c).map_source (C.mem_chart_source x), ?_⟩
    change T ((extChartAt I c).symm (extChartAt I c x)) ∈ (extChartAt I c').source
    rw [(extChartAt I c).left_inv (C.mem_chart_source x)]
    exact C.mem_chart_source (T x)
  have hDiff : DifferentiableAt ℝ (chartRep I T c c') (extChartAt I c x) :=
    ((contDiffOn_chartRep T.contMDiff c c').contDiffAt
      ((isOpen_chartDom T.continuous c c').mem_nhds hx)).differentiableAt one_ne_zero
  have hBase : HasFDerivAt (chartRep I T c c') (C.coordinates.derivative T x)
      (frameInChart D x 0 + extChartAt I c x) := by
    simpa only [map_zero, zero_add, C.derivative_eq_fderiv_chartRep T.contMDiff x] using hDiff.hasFDerivAt
  have hD : (D.step x : V →L[ℝ] V) = ((frameInChart D x').symm : E →L[ℝ] V).comp
      ((C.coordinates.derivative T x).comp (frameInChart D x : V →L[ℝ] E)) := by
    apply ContinuousLinearMap.ext
    intro v
    apply (D.frame x').injective
    change D.frame x' (D.step x v) = D.frame x' ((frameInChart D x').symm
      (C.coordinates.derivative T x (frameInChart D x v)))
    rw [show D.frame x' (D.step x v) = act (C.coordinates.matrixDerivative J T x) (D.frame x v)
      from D.step_eq x v]
    change Matrix.toEuclideanCLM (𝕜 := ℝ) (C.coordinates.matrixDerivative J T x) (D.frame x v) =
      D.frame x' ((frameInChart D x').symm (C.coordinates.derivative T x (frameInChart D x v)))
    rw [BorelTangentCoordinates.toEuclideanCLM_matrixDerivative_apply]
    simp [frameInChart]
  rw [hD]
  exact hasFDerivAt_affineRep (Ly := frameInChart D x') hBase

/-- Norm bounds for affine frames follow from the linear frame bounds and the
fixed Euclidean identification of the model space. -/
theorem norm_frameInChart_bounds (x : D.reg) :
    ‖(frameInChart D x : V →L[ℝ] E)‖ ≤ 2 * ‖(J.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] E)‖ ∧
      ‖((frameInChart D x).symm : E →L[ℝ] V)‖ ≤
        D.K x * ‖(J : E →L[ℝ] EuclideanSpace ℝ (Fin d))‖ := by
  constructor
  · change ‖(J.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] E).comp
      (D.frame x : V →L[ℝ] EuclideanSpace ℝ (Fin d))‖ ≤ _
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul_of_nonneg_left (D.norm_frame_le x) (norm_nonneg _)).trans_eq (mul_comm _ _))
  · change ‖((D.frame x).symm : EuclideanSpace ℝ (Fin d) →L[ℝ] V).comp
      (J : E →L[ℝ] EuclideanSpace ℝ (Fin d))‖ ≤ _
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right (D.norm_frame_symm_le x) (norm_nonneg _))

end RenormalisationCLT.PesinCharts
