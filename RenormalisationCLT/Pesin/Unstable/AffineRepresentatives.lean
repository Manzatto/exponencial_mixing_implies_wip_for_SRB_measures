import RenormalisationCLT.Pesin.Unstable.AffineCoordinates

/-! Coordinate representatives in recentered, linearly adapted charts. -/

open Set Metric
open scoped ContDiff

noncomputable section

namespace RenormalisationCLT.PesinUnstable.Charts

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A representative in affine charts, with both centres at zero. -/
def affineRep (T : M → M) (c c' x : M) (Lx Ly : V ≃L[ℝ] E) : V → V :=
  fun v => Ly.symm (chartRep I T c c' (Lx v + extChartAt I c x) - extChartAt I c' (T x))

theorem affineRep_zero {T : M → M} {c c' x : M} {Lx Ly : V ≃L[ℝ] E}
    (hx : x ∈ (extChartAt I c).source) : affineRep (I := I) T c c' x Lx Ly 0 = 0 := by
  simp only [affineRep, map_zero, zero_add, chartRep_apply, (extChartAt I c).left_inv hx, sub_self]

/-- When the input lies in the natural domain of the representative, the affine
representative maps into the target chart and represents the original dynamics there. -/
theorem affineRep_in_chart {T : M → M} {c c' x : M} {Lx Ly : V ≃L[ℝ] E} {v : V}
    (hv : Lx v + extChartAt I c x ∈ chartDom I T c c') :
    v ∈ (affineChart I c x Lx).source ∧
    affineRep (I := I) T c c' x Lx Ly v ∈ (affineChart I c' (T x) Ly).source ∧
    affineChart I c' (T x) Ly (affineRep (I := I) T c c' x Lx Ly v) =
      T (affineChart I c x Lx v) := by
  have hsrc : T ((extChartAt I c).symm (Lx v + extChartAt I c x)) ∈
      (extChartAt I c').source := hv.2
  have heq : Ly (affineRep (I := I) T c c' x Lx Ly v) + extChartAt I c' (T x) =
      extChartAt I c' (T ((extChartAt I c).symm (Lx v + extChartAt I c x))) := by
    rw [affineRep, Ly.apply_symm_apply, sub_add_cancel, chartRep_apply]
  refine ⟨(mem_affineChart_source I).mpr hv.1, (mem_affineChart_source I).mpr ?_, ?_⟩
  · rw [heq]
    exact (extChartAt I c').map_source hsrc
  · rw [affineChart_apply, affineChart_apply, heq, (extChartAt I c').left_inv hsrc]

/-- The derivative of an affine representative is the ordinary derivative
conjugated by the source and target frames. -/
theorem hasFDerivAt_affineRep {T : M → M} {c c' x : M} {Lx Ly : V ≃L[ℝ] E}
    {v : V} {D : E →L[ℝ] E}
    (hD : HasFDerivAt (chartRep I T c c') D (Lx v + extChartAt I c x)) :
    HasFDerivAt (affineRep (I := I) T c c' x Lx Ly)
      ((Ly.symm : E →L[ℝ] V).comp (D.comp (Lx : V →L[ℝ] E))) v := by
  have h₁ := Lx.toContinuousLinearMap.hasFDerivAt.add_const (extChartAt I c x) (x := v)
  have h₂ := (hD.comp v h₁).sub_const (extChartAt I c' (T x))
  exact Ly.symm.toContinuousLinearMap.hasFDerivAt.comp v h₂

/-- Hölder control in an ordinary chart pair transfers to an affine chart pair. -/
theorem norm_fderiv_affineRep_sub_le {T : M → M} {c c' x : M} {Lx Ly : V ≃L[ℝ] E}
    {p q : V} {B β : ℝ} (hB : 0 ≤ B) (hβ : 0 ≤ β)
    (hp : DifferentiableAt ℝ (chartRep I T c c') (Lx p + extChartAt I c x))
    (hq : DifferentiableAt ℝ (chartRep I T c c') (Lx q + extChartAt I c x))
    (h : ‖fderiv ℝ (chartRep I T c c') (Lx p + extChartAt I c x) -
        fderiv ℝ (chartRep I T c c') (Lx q + extChartAt I c x)‖ ≤
      B * ‖(Lx p + extChartAt I c x) - (Lx q + extChartAt I c x)‖ ^ β) :
    ‖fderiv ℝ (affineRep (I := I) T c c' x Lx Ly) p -
      fderiv ℝ (affineRep (I := I) T c c' x Lx Ly) q‖ ≤
      (‖(Ly.symm : E →L[ℝ] V)‖ * B * ‖(Lx : V →L[ℝ] E)‖ ^ (1 + β)) * ‖p - q‖ ^ β := by
  rw [(hasFDerivAt_affineRep hp.hasFDerivAt (Ly := Ly)).fderiv,
    (hasFDerivAt_affineRep hq.hasFDerivAt (Ly := Ly)).fderiv,
    ← ContinuousLinearMap.comp_sub, ← ContinuousLinearMap.sub_comp]
  let D := fderiv ℝ (chartRep I T c c') (Lx p + extChartAt I c x) -
    fderiv ℝ (chartRep I T c c') (Lx q + extChartAt I c x)
  let U := ‖(Ly.symm : E →L[ℝ] V)‖
  let W := ‖(Lx : V →L[ℝ] E)‖
  have hL : ‖(Lx p + extChartAt I c x) - (Lx q + extChartAt I c x)‖ ≤ W * ‖p - q‖ := by
    rw [add_sub_add_right_eq_sub, ← Lx.map_sub]
    exact Lx.toContinuousLinearMap.le_opNorm (p - q)
  have hR := Real.rpow_le_rpow (norm_nonneg _) hL hβ
  rw [Real.mul_rpow (norm_nonneg _) (norm_nonneg _)] at hR
  have hD : ‖D‖ ≤ B * (W ^ β * ‖p - q‖ ^ β) :=
    h.trans (mul_le_mul_of_nonneg_left hR hB)
  have hPow : W ^ (1 + β) = W * W ^ β := by
    rw [Real.rpow_add' (norm_nonneg _) (by positivity : 1 + β ≠ 0), Real.rpow_one]
  calc
    _ ≤ U * ‖D.comp (Lx : V →L[ℝ] E)‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ U * ((B * (W ^ β * ‖p - q‖ ^ β)) * W) := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right hD (norm_nonneg _))
    _ = _ := by
      change _ = (U * B * W ^ (1 + β)) * ‖p - q‖ ^ β
      rw [hPow]
      ring

end RenormalisationCLT.PesinUnstable.Charts
