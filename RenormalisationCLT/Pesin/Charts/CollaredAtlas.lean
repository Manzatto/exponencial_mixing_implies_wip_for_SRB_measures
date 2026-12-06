import RenormalisationCLT.Pesin.Oseledets.Trivialization
import RenormalisationCLT.Manifold.ThinBoundaries

/-! A choice of compatible tangent and manifold charts with controlled boundary mass. -/

open Bundle Filter MeasureTheory Set Metric
open scoped Bundle ENNReal Topology ContDiff Manifold

noncomputable section

namespace RenormalisationCLT.Pesin

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [MeasurableSpace M]

/-- A finite family of charts with collars inside their domains, a measurable choice
at each point, and quantitative clearance from changes of the chosen index. -/
structure CollaredTangentAtlas (μ : Measure M) where
  N : ℕ
  centre : Fin N → M
  inner : Fin N → ℝ
  outer : Fin N → ℝ
  inner_lt_outer : ∀ i, inner i < outer i
  closedBall_subset_source : ∀ i, closedBall (centre i) (outer i) ⊆ (extChartAt I (centre i)).source
  pick : M → Fin N
  measurable_pick : Measurable pick
  pick_mem : ∀ x, x ∈ ball (centre (pick x)) (inner (pick x))
  clearance : M → ℝ
  measurable_clearance : Measurable clearance
  pick_eq_of_dist_lt : ∀ x y, dist y x < clearance x → pick y = pick x
  boundaryMass : ℝ
  boundaryMass_nonneg : 0 ≤ boundaryMass
  measure_small_clearance : ∀ t > 0, μ {x | clearance x < t} ≤ ENNReal.ofReal (boundaryMass * t)
  coordinates : BorelTangentCoordinates I (M := M)
  norm_trivialization_le : ∀ i, ∀ x ∈ closedBall (centre i) (outer i),
    ‖(trivializationAt E (TangentSpace I) (centre i)).continuousLinearMapAt ℝ x‖ ≤ coordinates.bound ∧
      ‖(trivializationAt E (TangentSpace I) (centre i)).symmL ℝ x‖ ≤ coordinates.bound
  coordinates_eq : ∀ x,
    (coordinates.equiv x : TangentSpace I x →L[ℝ] E) =
      (trivializationAt E (TangentSpace I) (centre (pick x))).continuousLinearMapAt ℝ x

/-- Compactness gives a finite atlas with collars and linear bounds on the measure
of the places where the chart choice changes over a small distance. -/
theorem exists_collaredTangentAtlas [CompactSpace M] [Nonempty M] [BorelSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (μ : Measure M) [IsFiniteMeasure μ] : Nonempty (CollaredTangentAtlas I μ) := by
  classical
  let τ (x : M) := trivializationAt E (TangentSpace I) x
  have hlocal (x : M) : ∃ B R : ℝ, 0 < B ∧ 0 < R ∧
      ball x R ⊆ (τ x).baseSet ∧ ∀ y ∈ ball x R,
        ‖(τ x).continuousLinearMapAt ℝ y‖ ≤ B ∧ ‖(τ x).symmL ℝ y‖ ≤ B := by
    obtain ⟨C, hC, hC'⟩ := eventually_norm_trivializationAt_lt E (TangentSpace I) x
    obtain ⟨D, hD, hD'⟩ := eventually_norm_symmL_trivializationAt_lt E (TangentSpace I) x
    have ht : (τ x).baseSet ∈ 𝓝 x :=
      (τ x).open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' x)
    obtain ⟨R, hR, hsub⟩ := Metric.mem_nhds_iff.mp (inter_mem ht (hC'.and hD'))
    exact ⟨max C D, R, hC.trans_le (le_max_left _ _), hR, hsub.trans inter_subset_left,
      fun y hy => ⟨((hsub hy).2.1.le).trans (le_max_left _ _),
        ((hsub hy).2.2.le).trans (le_max_right _ _)⟩⟩
  choose B R hB hR hsource hbound using hlocal
  have hnhds (x : M) : ball x (R x / 4) ∈ 𝓝 x :=
    ball_mem_nhds x (div_pos (hR x) (by norm_num))
  obtain ⟨s, hs⟩ := finite_cover_nhds hnhds
  have hCover (x : M) : ∃ i : s, x ∈ ball (i : M) (R i / 4) := by
    have hx : x ∈ ⋃ y ∈ s, ball y (R y / 4) := by rw [hs]; exact mem_univ _
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp hx
    exact ⟨⟨y, hy⟩, hxy⟩
  let n := Fintype.card ↥s
  let e : ↥s ≃ Fin n := Fintype.equivFin _
  have : Nonempty (Fin n) := ⟨e ((hCover (Classical.choice ‹Nonempty M›)).choose)⟩
  let c (i : Fin n) : M := e.symm i
  let lo (i : Fin n) := R (c i) / 4
  let hi (i : Fin n) := R (c i) / 2
  have hlo (i : Fin n) : lo i < hi i := by dsimp [lo, hi]; linarith [hR (c i)]
  have hcv (x : M) : ∃ i, x ∈ ball (c i) (lo i) := by
    obtain ⟨j, hj⟩ := hCover x
    refine ⟨e j, ?_⟩
    simpa only [lo, c, e.symm_apply_apply] using hj
  obtain ⟨r, p, w, K, hr, hp, hmem, hw, hK, hmass, hstable⟩ :=
    Manifold.exists_ball_cover_selection μ c lo hi hlo hcv
  have hclose (i : Fin n) : closedBall (c i) (hi i) ⊆ ball (c i) (R (c i)) := by
    apply closedBall_subset_ball
    dsimp [hi]
    linarith [hR (c i)]
  have hbase (x : M) : x ∈ (τ (c (p x))).baseSet :=
    hsource _ (hclose _ (ball_subset_closedBall ((ball_subset_ball (hr (p x)).2.le) (hmem x))))
  let C := 1 + ∑ i, B (c i)
  have hC : 0 < C := by
    dsimp [C]
    have hsum := Finset.sum_nonneg (s := Finset.univ) (f := fun i => B (c i))
      (fun i _ => (hB (c i)).le)
    linarith
  have hBounds (i : Fin n) (x : M) (hx : x ∈ closedBall (c i) (hi i)) :
      ‖(τ (c i)).continuousLinearMapAt ℝ x‖ ≤ C ∧ ‖(τ (c i)).symmL ℝ x‖ ≤ C := by
    have hNorm := hbound _ _ (hclose _ hx)
    have hB' : B (c i) ≤ C :=
      (Finset.single_le_sum (f := fun i => B (c i)) (fun i _ => (hB (c i)).le)
        (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)
    exact ⟨hNorm.1.trans hB', hNorm.2.trans hB'⟩
  let Q := BorelTangentCoordinates.ofChartSelection I c p hp hbase C hC
    (fun x => hBounds _ x (ball_subset_closedBall ((ball_subset_ball (hr (p x)).2.le) (hmem x))))
  refine ⟨⟨n, c, r, hi, fun i => (hr i).2, ?_, p, hp, hmem, w, hw, hstable, K, hK, hmass, Q, hBounds, ?_⟩⟩
  · intro i
    rw [extChartAt_source, ← TangentBundle.trivializationAt_baseSet (I := I)]
    exact (hclose i).trans (hsource _)
  · intro x
    change ((τ (c (p x))).continuousLinearEquivAt ℝ x (hbase x) : TangentSpace I x →L[ℝ] E) = _
    rw [Trivialization.coe_continuousLinearEquivAt_eq']

end RenormalisationCLT.Pesin
