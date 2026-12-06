import RenormalisationCLT.Pesin.Unstable.ChartsTransition

/-! Recentring a smooth chart and applying an adapted linear frame. -/

open Set Filter Topology Manifold
open scoped ContDiff

noncomputable section

namespace RenormalisationCLT.PesinUnstable.Charts

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- An extended chart on a boundaryless manifold is an open partial homeomorphism. -/
def openExtChart (c : M) : OpenPartialHomeomorph M E where
  toPartialEquiv := extChartAt I c
  open_source := isOpen_extChartAt_source c
  open_target := isOpen_extChartAt_target c
  continuousOn_toFun := continuousOn_extChartAt c
  continuousOn_invFun := continuousOn_extChartAt_symm c

/-- Coordinates based at `x`, using the smooth chart at `c` and the linear frame `L`. -/
def affineChart (c x : M) (L : V ≃L[ℝ] E) : OpenPartialHomeomorph V M :=
  (L.toHomeomorph.trans (Homeomorph.addRight (extChartAt I c x))).toOpenPartialHomeomorph.trans
    (openExtChart I c).symm

theorem affineChart_apply (c x : M) (L : V ≃L[ℝ] E) (v : V) :
    affineChart I c x L v = (extChartAt I c).symm (L v + extChartAt I c x) := rfl

theorem affineChart_symm_apply (c x y : M) (L : V ≃L[ℝ] E) :
    (affineChart I c x L).symm y = L.symm (extChartAt I c y - extChartAt I c x) := by
  change L.symm (extChartAt I c y + -extChartAt I c x) = _
  rw [sub_eq_add_neg]

theorem mem_affineChart_source {c x : M} {L : V ≃L[ℝ] E} {v : V} :
    v ∈ (affineChart I c x L).source ↔ L v + extChartAt I c x ∈ (extChartAt I c).target := by
  rw [affineChart, OpenPartialHomeomorph.trans_source]
  exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩

theorem affineChart_zero {c x : M} (L : V ≃L[ℝ] E) (hx : x ∈ (extChartAt I c).source) :
    affineChart I c x L 0 = x := by
  rw [affineChart_apply, map_zero, zero_add, (extChartAt I c).left_inv hx]

/-- In two sets of coordinates derived from the same chart, the coordinate change
is affine on the source of the first chart. -/
theorem hasFDerivAt_affineChart_transition {c x y : M} {Lx Ly : V ≃L[ℝ] E} {v : V}
    (hv : v ∈ (affineChart I c x Lx).source) :
    HasFDerivAt ((affineChart I c y Ly).symm ∘ affineChart I c x Lx)
      ((Ly.symm : E →L[ℝ] V).comp (Lx : V →L[ℝ] E)) v := by
  have hnear : (affineChart I c y Ly).symm ∘ affineChart I c x Lx =ᶠ[𝓝 v]
      fun w => Ly.symm (Lx w + extChartAt I c x - extChartAt I c y) := by
    filter_upwards [(affineChart I c x Lx).open_source.mem_nhds hv] with w hw
    have harg := (mem_affineChart_source I).mp hw
    rw [Function.comp_apply, affineChart_symm_apply, affineChart_apply, (extChartAt I c).right_inv harg]
  apply HasFDerivAt.congr_of_eventuallyEq _ hnear
  exact Ly.symm.toContinuousLinearMap.hasFDerivAt.comp v
    ((Lx.toContinuousLinearMap.hasFDerivAt.add_const _).sub_const _)

/-- The derivative of the coordinate change differs from the identity by the
difference of the frames composed with the inverse frame at the target. -/
theorem norm_fderiv_affineChart_transition_sub_id_le {c x y : M} {Lx Ly : V ≃L[ℝ] E} {v : V}
    (hv : v ∈ (affineChart I c x Lx).source) :
    ‖fderiv ℝ ((affineChart I c y Ly).symm ∘ affineChart I c x Lx) v -
      ContinuousLinearMap.id ℝ V‖ ≤
      ‖(Ly.symm : E →L[ℝ] V)‖ * ‖(Lx : V →L[ℝ] E) - (Ly : V →L[ℝ] E)‖ := by
  rw [(hasFDerivAt_affineChart_transition I hv).fderiv]
  have hI : (Ly.symm : E →L[ℝ] V).comp (Ly : V →L[ℝ] E) = ContinuousLinearMap.id ℝ V := by
    apply ContinuousLinearMap.ext
    intro u
    exact Ly.symm_apply_apply u
  rw [← hI, ← ContinuousLinearMap.comp_sub]
  exact ContinuousLinearMap.opNorm_comp_le _ _

end RenormalisationCLT.PesinUnstable.Charts
