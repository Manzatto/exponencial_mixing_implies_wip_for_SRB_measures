import RenormalisationCLT.Manifold.ChartMetric
import RenormalisationCLT.Pesin.Charts.TangentRepresentative
import RenormalisationCLT.Pesin.Unstable.UniformRepresentatives

/-! Uniform bounds in fixed charts and chart pairs on their compact collars. -/

open Bundle Set Filter Metric Manifold
open scoped Bundle ContDiff Manifold Topology

noncomputable section

namespace RenormalisationCLT.Pesin.CollaredTangentAtlas

open PesinUnstable.Charts

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [MeasurableSpace M]
  {μ : MeasureTheory.Measure M} (C : CollaredTangentAtlas I μ)

/-- A representative of the dynamics is uniformly C¹ with Hölder derivative near
the compact part where its input and output both lie in the specified collars. -/
theorem exists_chartRep_bounds [FiniteDimensional ℝ E] {T : M → M} {β : ℝ}
    (hT : IsC1PlusHolder I I β T) (hβ : 0 < β) (hβ1 : β ≤ 1) (i j : Fin C.N) :
    let S := closedBall (C.centre i) (C.outer i) ∩ T ⁻¹' closedBall (C.centre j) (C.outer j)
    let φ := extChartAt I (C.centre i)
    let g := chartRep I T (C.centre i) (C.centre j)
    ∃ r > 0, ∃ A ≥ (0 : ℝ), let U := cthickening r (φ '' S)
      U ⊆ chartDom I T (C.centre i) (C.centre j) ∧
      ContDiffOn ℝ 1 g U ∧ HolderOn (fderiv ℝ g) U A β := by
  let φ := extChartAt I (C.centre i)
  let S := closedBall (C.centre i) (C.outer i) ∩ T ⁻¹' closedBall (C.centre j) (C.outer j)
  have hS : IsCompact S :=
    (isClosed_closedBall.inter (isClosed_closedBall.preimage hT.contMDiff.continuous)).isCompact
  have hs : S ⊆ φ.source := fun _ hx => C.closedBall_subset_source i hx.1
  have hK := hS.image_of_continuousOn ((continuousOn_extChartAt _).mono hs)
  have hdom : φ '' S ⊆ chartDom I T (C.centre i) (C.centre j) := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨φ.map_source (hs hx), ?_⟩
    change T (φ.symm (φ x)) ∈ (extChartAt I (C.centre j)).source
    rw [φ.left_inv (hs hx)]
    exact C.closedBall_subset_source j hx.2
  obtain ⟨r, hr, A, hA, hU, hD, hHold⟩ :=
    exists_uniform_fderiv_chartRep_of_isCompact hT hβ hβ1 (C.centre i) (C.centre j) hK hdom
  exact ⟨r, hr, A, hA, hU, fun z hz => (hD z hz).contDiffWithinAt, hHold⟩

variable [IsRiemannianManifold I M]

omit [I.Boundaryless] [CompactSpace M] in
/-- Close points in a fixed inner collar have chart coordinates whose distance
is bounded by the tangent trivialization constant times their distance. -/
theorem dist_extChartAt_le (i : Fin C.N) {s : ℝ} {x y : M}
    (hx : x ∈ closedBall (C.centre i) s) (hy : dist y x < C.outer i - s) :
    dist (extChartAt I (C.centre i) y) (extChartAt I (C.centre i) x) ≤
      C.coordinates.bound * dist y x := by
  have hsub : ball x (C.outer i - s) ⊆ closedBall (C.centre i) (C.outer i) := by
    intro z hz
    have hz' := dist_triangle z x (C.centre i)
    rw [mem_ball] at hz
    rw [mem_closedBall] at hx ⊢
    linarith
  have hchart : ball x (C.outer i - s) ⊆ (chartAt H (C.centre i)).source := by
    rw [← extChartAt_source (I := I)]
    exact hsub.trans (C.closedBall_subset_source i)
  apply Manifold.dist_coord_le_of_norm_mfderiv_ball C.coordinates.bound_pos hy
    (contMDiffOn_extChartAt.mono hchart)
  intro z hz
  rw [← TangentBundle.continuousLinearMapAt_trivializationAt (hchart hz)]
  exact (C.norm_trivialization_le i z (hsub hz)).1

/-- The selected chart is Lipschitz between any two points of its inner collar. -/
theorem exists_lipschitzOn_collar (i : Fin C.N) {s : ℝ} (hs : s < C.outer i) :
    ∃ B ≥ (1 : ℝ), ∀ x ∈ closedBall (C.centre i) s, ∀ y ∈ closedBall (C.centre i) s,
        dist (extChartAt I (C.centre i) y) (extChartAt I (C.centre i) x) ≤ B * dist y x := by
  let φ := extChartAt I (C.centre i)
  let S := closedBall (C.centre i) s
  let V := φ '' S
  have hSrc : S ⊆ φ.source :=
    (closedBall_subset_closedBall hs.le).trans (C.closedBall_subset_source i)
  have hV : IsCompact V :=
    isClosed_closedBall.isCompact.image_of_continuousOn ((continuousOn_extChartAt _).mono hSrc)
  let g := C.outer i - s
  have hg : 0 < g := sub_pos.mpr hs
  let B := max 1 (max C.coordinates.bound (Metric.diam V / g))
  refine ⟨B, le_max_left _ _, ?_⟩
  intro x hx y hy
  by_cases hn : dist y x < g
  · exact (C.dist_extChartAt_le i hx hn).trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_right _ _)) dist_nonneg)
  · have hbound : Metric.diam V ≤ B * g :=
      (div_le_iff₀ hg).mp ((le_max_right _ _).trans (le_max_right _ _))
    exact (dist_le_diam_of_mem hV.isBounded (mem_image_of_mem φ hy) (mem_image_of_mem φ hx)).trans
      (hbound.trans (mul_le_mul_of_nonneg_left (le_of_not_gt hn) (zero_le_one.trans (le_max_left _ _))))

/-- A coordinate ball of uniform positive radius fits inside the inverse chart
over every point of the inner collar, with a Riemannian Lipschitz bound there. -/
theorem exists_inverseBounds (i : Fin C.N) {s : ℝ}
    (hi : C.inner i < s) (ho : s ≤ C.outer i) :
    ∃ r > 0, ∀ x ∈ closedBall (C.centre i) (C.inner i),
      let φ := extChartAt I (C.centre i)
      let U := ball (φ x) r
      U ⊆ φ.target ∧ MapsTo φ.symm U (ball (C.centre i) s) ∧
        ∀ p ∈ U, ∀ q ∈ U, dist (φ.symm p) (φ.symm q) ≤ C.coordinates.bound * dist p q := by
  let φ := extChartAt I (C.centre i)
  let S := closedBall (C.centre i) (C.inner i)
  have hSrc : S ⊆ φ.source :=
    (closedBall_subset_closedBall (C.inner_lt_outer i).le).trans (C.closedBall_subset_source i)
  have hK : IsCompact (φ '' S) :=
    isClosed_closedBall.isCompact.image_of_continuousOn ((continuousOn_extChartAt _).mono hSrc)
  let V := φ.target ∩ φ.symm ⁻¹' ball (C.centre i) s
  have hV : IsOpen V := (continuousOn_extChartAt_symm _).isOpen_inter_preimage
    (isOpen_extChartAt_target _) isOpen_ball
  have hKV : φ '' S ⊆ V := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨φ.map_source (hSrc hx), ?_⟩
    change φ.symm (φ x) ∈ ball (C.centre i) s
    rw [φ.left_inv (hSrc hx)]
    exact closedBall_subset_ball hi hx
  obtain ⟨r, hr, hrV⟩ := hK.exists_cthickening_subset_open hV hKV
  refine ⟨r, hr, fun x hx => ?_⟩
  let U := ball (φ x) r
  have hUV : U ⊆ V := (ball_subset_closedBall.trans
    (closedBall_subset_cthickening (mem_image_of_mem φ hx) r)).trans hrV
  refine ⟨fun p hp => (hUV hp).1, fun p hp => (hUV hp).2, ?_⟩
  intro p hp q hq
  apply Manifold.dist_manifold_le_of_norm_mfderiv_ball C.coordinates.bound_pos.le hp hq
    ((contMDiffOn_extChartAt_symm (C.centre i)).mono fun z hz => (hUV hz).1)
  intro z hz
  have hzV := hUV hz
  have hsrc : φ.symm z ∈ (chartAt H (C.centre i)).source := by
    rw [← extChartAt_source (I := I)]
    exact φ.map_target hzV.1
  rw [← mfderivWithin_univ, ← I.range_eq_univ, ← φ.right_inv hzV.1,
    ← TangentBundle.symmL_trivializationAt hsrc]
  rw [φ.right_inv hzV.1]
  exact (C.norm_trivialization_le i _ (ball_subset_closedBall (ball_subset_ball ho hzV.2))).2

end RenormalisationCLT.Pesin.CollaredTangentAtlas
