import RenormalisationCLT.Manifold.RiemannianModel
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! A smooth finite-dimensional embedding that controls Riemannian distances. -/

open Bundle Filter Function Metric Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace RenormalisationCLT.Manifold

universe u

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type u} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

private theorem separated_pairs_bound {X Y : Type*} [MetricSpace X] [CompactSpace X] [MetricSpace Y]
    {e : X → Y} (he : Continuous e) (hInj : Injective e) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K ≥ (0 : ℝ), ∀ x y : X, δ ≤ dist x y → dist x y ≤ K * dist (e x) (e y) := by
  let P : Set (X × X) := {p | δ ≤ dist p.1 p.2}
  by_cases hPn : P.Nonempty
  · have hP : IsCompact P := isCompact_univ.of_isClosed_subset
      (isClosed_le continuous_const (continuous_fst.dist continuous_snd)) (subset_univ _)
    let q (p : X × X) : ℝ := dist (e p.1) (e p.2)
    have hq : Continuous q := (he.comp continuous_fst).dist (he.comp continuous_snd)
    obtain ⟨p, hp, hm⟩ := hP.exists_isMinOn hPn hq.continuousOn
    have hxy : p.1 ≠ p.2 := by
      intro h
      exact hδ.not_ge (by simpa only [h, dist_self] using (show δ ≤ dist p.1 p.2 from hp))
    have hmin : 0 < q p := dist_pos.mpr fun h => hxy (hInj h)
    let D := diam (univ : Set X)
    have hK : 0 ≤ D / q p := div_nonneg diam_nonneg hmin.le
    refine ⟨D / q p, hK, fun x y hxy' => ?_⟩
    have hbound : q p ≤ q (x, y) := (isMinOn_iff.mp hm) (x, y) hxy'
    calc
      dist x y ≤ D := dist_le_diam_of_mem isBounded_of_compactSpace (mem_univ x) (mem_univ y)
      _ = D / q p * q p := (div_mul_cancel₀ _ hmin.ne').symm
      _ ≤ D / q p * q (x, y) := mul_le_mul_of_nonneg_left hbound hK
  · exact ⟨0, le_rfl, fun x y h => (hPn ⟨(x, y), h⟩).elim⟩

set_option maxHeartbeats 800000 in
/-- A Whitney embedding with a uniform inverse Lipschitz bound for the
Riemannian distance. Each small pair shares a chart coordinate of the
embedding. Compactness handles pairs that are separated in the domain. -/
theorem exists_smooth_embedding_controls_dist :
    ∃ (ι : Type u) (inst : Fintype ι), letI := inst
      ∃ (e : M → ι → E × ℝ) (C : ℝ), 1 ≤ C ∧ ContMDiff I 𝓘(ℝ, ι → E × ℝ) ∞ e ∧
        ∀ x y : M, dist x y ≤ C * dist (e x) (e y) := by
  classical
  choose A r hGood using fun c : M => exists_goodChart (I := I) c
  let U (c : M) := (extChartAt I c).source ∩
    (extChartAt I c) ⁻¹' ball (extChartAt I c c) (r c)
  have hU (c : M) : U c ∈ 𝓝 c := by
    have hOpen : IsOpen (U c) :=
      (continuousOn_extChartAt c).isOpen_inter_preimage (isOpen_extChartAt_source c) isOpen_ball
    exact hOpen.mem_nhds ⟨mem_extChartAt_source c, mem_ball_self (hGood c).pos⟩
  obtain ⟨ι, f, hf⟩ := SmoothBumpCovering.exists_isSubordinate I isClosed_univ
    (fun x _ => hU x)
  let := f.fintype
  let e (x : M) (i : ι) := (f i x • extChartAt I (f.c i) x, f i x)
  have he : ContMDiff I 𝓘(ℝ, ι → E × ℝ) ∞ e :=
    contMDiff_pi_module_iff.mpr fun i =>
      ((f i).contMDiff_smul contMDiffOn_extChartAt).prodMk_space (f i).contMDiff
  have hInj : Injective e := by
    intro x y hxy
    let i := f.ind x (mem_univ x)
    have hx : f i x = 1 := f.apply_ind x (mem_univ x)
    have hy : f i y = 1 := (congrArg Prod.snd (congrFun hxy i)).symm.trans hx
    have hc := congrArg Prod.fst (congrFun hxy i)
    exact (extChartAt I (f.c i)).injOn (f.mem_extChartAt_source_of_eq_one hx)
      (f.mem_extChartAt_source_of_eq_one hy) (by simpa only [e, hx, hy, one_smul] using hc)
  let B := 1 + ∑ i : ι, ‖(A (f.c i) : E →L[ℝ] E)‖
  have hB : 1 ≤ B := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  have hBi (i : ι) : ‖(A (f.c i) : E →L[ℝ] E)‖ ≤ B :=
    (Finset.single_le_sum (fun j _ => norm_nonneg (A (f.c j) : E →L[ℝ] E))
      (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)
  let V (i : ι) := interior {x : M | f i x = 1}
  have hV : ∀ i, IsOpen (V i) := fun _ => isOpen_interior
  have hCover : (univ : Set M) ⊆ ⋃ i, V i := by
    intro x hx
    exact mem_iUnion.mpr ⟨f.ind x hx, mem_interior_iff_mem_nhds.mpr (f.eventuallyEq_one x hx)⟩
  obtain ⟨δ, hδ, hNear⟩ := lebesgue_number_lemma_of_metric isCompact_univ hV hCover
  have hSmall {x y : M} (hxy : dist x y < δ) :
      dist x y ≤ (lam * B) * dist (e x) (e y) := by
    obtain ⟨i, hi⟩ := hNear x (mem_univ x)
    have hx : f i x = 1 :=
      (interior_subset (s := {z : M | f i z = 1})) (hi (mem_ball_self hδ))
    have hy : f i y = 1 := (interior_subset (s := {z : M | f i z = 1}))
      (hi (mem_ball.mpr (by simpa only [dist_comm] using hxy)))
    let c := f.c i
    have hxu : x ∈ U c := hf.support_subset i (mem_support.mpr (by rw [hx]; exact one_ne_zero))
    have hyu : y ∈ U c := hf.support_subset i (mem_support.mpr (by rw [hy]; exact one_ne_zero))
    have hChart := dist_extChartAt_symm_le (hGood c) hxu.2 hyu.2
    rw [(extChartAt I c).left_inv hxu.1, (extChartAt I c).left_inv hyu.1] at hChart
    have hCoord :
        dist (extChartAt I c y) (extChartAt I c x) ≤ dist (e x) (e y) := by
      have hx' : (e x i).1 = extChartAt I c x := by
        simp only [e, c, hx, one_smul]
      have hy' : (e y i).1 = extChartAt I c y := by
        simp only [e, c, hy, one_smul]
      rw [dist_comm, ← hx', ← hy']
      exact (by rw [Prod.dist_eq]; exact le_max_left _ _ :
        dist (e x i).1 (e y i).1 ≤ dist (e x i) (e y i)).trans (dist_le_pi_dist (e x) (e y) i)
    refine hChart.trans ?_
    calc
      _ ≤ lam * (‖(A c : E →L[ℝ] E)‖ * ‖extChartAt I c y - extChartAt I c x‖) :=
        mul_le_mul_of_nonneg_left ((A c : E →L[ℝ] E).le_opNorm _) lam_pos.le
      _ ≤ lam * (B * dist (e x) (e y)) := mul_le_mul_of_nonneg_left
        (mul_le_mul (hBi i) (by simpa only [dist_eq_norm] using hCoord) (norm_nonneg _)
          (zero_le_one.trans hB)) lam_pos.le
      _ = _ := by ring
  obtain ⟨K, _, hK⟩ := separated_pairs_bound (e := e) he.continuous hInj hδ
  let C := max 1 (max (lam * B) K)
  refine ⟨ι, inferInstance, e, C, le_max_left _ _, he, fun x y => ?_⟩
  rcases lt_or_ge (dist x y) δ with h | h
  · exact (hSmall h).trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_right _ _)) dist_nonneg)
  · exact (hK x y h).trans (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_right _ _)) dist_nonneg)

end RenormalisationCLT.Manifold
