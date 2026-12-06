import RenormalisationCLT.Manifold.RiemannianDistance

/-! Quantitative openness of chart maps from a lower distance bound. -/

open Set Metric MeasureTheory Manifold Bundle
open scoped ENNReal Manifold

namespace RenormalisationCLT.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]

include I

/-- In the Riemannian distance, a point in an open ball can be joined to the centre
by a preconnected subset of that ball. -/
theorem exists_preconnected_subset_ball {x y : M} {r : ℝ} (hy : y ∈ ball x r) :
    ∃ s : Set M, IsPreconnected s ∧ x ∈ s ∧ y ∈ s ∧ s ⊆ ball x r := by
  have hdist : riemannianEDist I x y < ENNReal.ofReal r := by
    rw [← IsRiemannianManifold.out (I := I), edist_dist, dist_comm]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg).2 hy
  obtain ⟨γ, hγ0, hγ1, hγ, hlen⟩ := exists_lt_of_riemannianEDist_lt hdist
  refine ⟨γ '' Icc 0 1, isPreconnected_Icc.image _ hγ.continuousOn,
    ⟨0, left_mem_Icc.2 zero_le_one, hγ0⟩, ⟨1, right_mem_Icc.2 zero_le_one, hγ1⟩, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  have htlen : riemannianEDist I x (γ t) ≤ pathELength I γ 0 t :=
    riemannianEDist_le_pathELength (hγ.mono (Icc_subset_Icc_right ht.2)) hγ0 rfl ht.1
  rw [← IsRiemannianManifold.out (I := I), edist_dist, dist_comm] at htlen
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg).1 <|
    (htlen.trans (pathELength_mono le_rfl ht.2)).trans_lt hlen

/-- If distances are expanded by at least a factor `a` on the chart ball, its image
contains the ambient Riemannian ball of radius `a * r`. -/
theorem ball_subset_image_of_le_dist {V : Type*} [NormedAddCommGroup V] [ProperSpace V]
    (e : OpenPartialHomeomorph V M) {p : V} {a r : ℝ} (ha : 0 < a)
    (he : ball p r ⊆ e.source)
    (hle : ∀ q ∈ ball p r, a * dist q p ≤ dist (e q) (e p)) :
    ball (e p) (a * r) ⊆ e '' ball p r := by
  intro y hy
  have hydiv : dist y (e p) / a < r := (div_lt_iff₀ ha).2
    ((mem_ball.mp hy).trans_eq (mul_comm a r))
  obtain ⟨r', hyr', hr'⟩ := exists_between hydiv
  have hr'pos : 0 < r' :=
    (div_nonneg dist_nonneg ha.le).trans_lt hyr'
  have hsets : closedBall p r' ⊆ ball p r := fun q hq =>
    (mem_closedBall.mp hq).trans_lt hr'
  obtain ⟨s, hconn, hcentre, hy', hs⟩ :=
    exists_preconnected_subset_ball (I := I) (x := e p) (y := y) (r := a * r')
      (mem_ball.mpr (((div_lt_iff₀ ha).1 hyr').trans_eq (mul_comm _ _)))
  have hopen : IsOpen (e '' ball p r') :=
    e.isOpen_image_of_subset_source isOpen_ball (ball_subset_closedBall.trans (hsets.trans he))
  have hclosed : IsClosed (e '' closedBall p r') :=
    ((isCompact_closedBall p r').image_of_continuousOn (e.continuousOn.mono (hsets.trans he))).isClosed
  have hcl : closure (e '' ball p r') ⊆ e '' closedBall p r' :=
    closure_minimal (image_mono ball_subset_closedBall) hclosed
  have hins : closure (e '' ball p r') ∩ s ⊆ e '' ball p r' := by
    intro z hz
    obtain ⟨q, hq, rfl⟩ := hcl hz.1
    have hl := hle q (hsets hq)
    have hu : dist (e q) (e p) < a * r' := mem_ball.mp (hs hz.2)
    exact mem_image_of_mem e (mem_ball.mpr ((mul_lt_mul_iff_right₀ ha).1 (hl.trans_lt hu)))
  have hin := hconn.subset_of_closure_inter_subset hopen
    ⟨e p, hcentre, mem_image_of_mem e (mem_ball_self hr'pos)⟩ hins
  exact image_mono (ball_subset_ball hr'.le) (hin hy')

end RenormalisationCLT.Manifold
