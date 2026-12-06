import RenormalisationCLT.Manifold.RiemannianDistance

/-!
# Local differential bounds and Riemannian distance

A differential bound on a ball controls the distance of an image point from the image of the
centre. Nearly shortest paths between the two endpoints stay inside the ball.
-/

open Set Filter Bundle Manifold Metric MeasureTheory
open scoped Topology Manifold ContDiff ENNReal NNReal

noncomputable section

namespace RenormalisationCLT.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [MetricSpace N] [ChartedSpace H' N]
  [RiemannianBundle (fun x : N ↦ TangentSpace J x)] [IsRiemannianManifold J N]

omit [IsRiemannianManifold I M] [IsRiemannianManifold J N] in
private theorem pathELength_comp_le (f : M → N) (hf : ContMDiff I J 1 f)
    {γ : ℝ → M} (hγ : CMDiff[Icc 0 1] 1 γ) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ t ∈ Icc 0 1, ‖mfderiv I J f (γ t)‖ ≤ C) :
    pathELength J (f ∘ γ) 0 1 ≤ ENNReal.ofReal C * pathELength I γ 0 1 := by
  simp only [pathELength_eq_lintegral_mfderiv_Ioo, ← lintegral_const_mul' _ _
    ENNReal.ofReal_ne_top]
  apply setLIntegral_mono' measurableSet_Ioo
  intro t ht
  have ht' : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
  have hγt : MDiffAt γ t := ((hγ t ht').mdifferentiableWithinAt one_ne_zero).mdifferentiableAt
    (Icc_mem_nhds ht.1 ht.2)
  have hcomp := mfderiv_comp t (hf.mdifferentiable one_ne_zero (γ t)) hγt
  change ‖mfderiv (𝓘(ℝ)) J (f ∘ γ) t 1‖ₑ ≤ ENNReal.ofReal C * ‖mfderiv (𝓘(ℝ)) I γ t 1‖ₑ
  rw [hcomp, ContinuousLinearMap.comp_apply]
  have h := ((mfderiv I J f (γ t)).le_opNorm (mfderiv (𝓘(ℝ)) I γ t 1)).trans
    (mul_le_mul_of_nonneg_right (hbound t ht') (norm_nonneg _))
  simpa only [ENNReal.ofReal_mul hC, ofReal_norm] using ENNReal.ofReal_le_ofReal h

/-- A bound for the differential on a metric ball yields the corresponding distance bound from
the centre, even when the bound is only known on that ball. -/
theorem dist_map_le_of_norm_mfderiv_ball (f : M → N) (hf : ContMDiff I J 1 f)
    {x y : M} {δ C : ℝ} (hC : 0 < C) (hy : dist y x < δ)
    (hbound : ∀ z ∈ Metric.ball x δ, ‖mfderiv I J f z‖ ≤ C) :
    dist (f y) (f x) ≤ C * dist y x := by
  by_contra! h
  obtain ⟨r, hyr, hr⟩ := exists_between (lt_min hy ((lt_div_iff₀' hC).2 h))
  have hrδ := hr.trans_le (min_le_left _ _)
  have hrC := (lt_div_iff₀' hC).1 (hr.trans_le (min_le_right _ _))
  have hr0 : 0 ≤ r := dist_nonneg.trans hyr.le
  have hdist : riemannianEDist I x y < ENNReal.ofReal r := by
    rw [← IsRiemannianManifold.out (I := I), edist_dist, dist_comm]
    exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg |>.2 hyr
  obtain ⟨γ, hγ0, hγ1, hγ, hlen⟩ := exists_lt_of_riemannianEDist_lt hdist
  have hpath (t : ℝ) (ht : t ∈ Icc 0 1) : γ t ∈ Metric.ball x δ := by
    have hseg : riemannianEDist I x (γ t) ≤ pathELength I γ 0 t :=
      riemannianEDist_le_pathELength (hγ.mono (Icc_subset_Icc_right ht.2)) hγ0 rfl ht.1
    rw [← IsRiemannianManifold.out (I := I), edist_dist, dist_comm] at hseg
    have hlt := (hseg.trans (pathELength_mono le_rfl ht.2)).trans_lt hlen
    exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg).1 hlt).trans hrδ
  have hγf : CMDiff[Icc 0 1] 1 (f ∘ γ) := hf.comp_contMDiffOn hγ
  have hdistf : riemannianEDist J (f x) (f y) ≤ pathELength J (f ∘ γ) 0 1 :=
    riemannianEDist_le_pathELength hγf (congrArg f hγ0) (congrArg f hγ1) zero_le_one
  have hfbound := hdistf.trans (pathELength_comp_le f hf hγ hC.le
    (fun t ht => hbound (γ t) (hpath t ht)))
  rw [← IsRiemannianManifold.out (I := J), edist_dist, dist_comm] at hfbound
  have hfinal : ENNReal.ofReal (dist (f y) (f x)) ≤ ENNReal.ofReal (C * r) :=
    hfbound.trans ((mul_le_mul_right hlen.le _).trans_eq (ENNReal.ofReal_mul hC.le).symm)
  exact (not_le_of_gt hrC) ((ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC.le hr0)).1 hfinal)

end RenormalisationCLT.Manifold
