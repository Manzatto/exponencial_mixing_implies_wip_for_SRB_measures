import RenormalisationCLT.Manifold.ThinBoundaries
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Compactness.Compact

/-! The small-boundary partition used in the first step of the good-box construction. -/

open Set Metric MeasureTheory
open scoped ENNReal

namespace RenormalisationCLT.Pesin.Maldonado

variable {X : Type*} [MetricSpace X] {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- Open atoms subordinate to a ball cover. Earlier closed balls are removed,
so the omitted points are confined to the finitely many spheres. -/
noncomputable def ballCoverAtom (c : ι → X) (r : ι → ℝ) (i : ι) : Set X :=
  ball (c i) (r i) \ ⋃ j ∈ (Finset.univ.filter (fun j => j < i)), closedBall (c j) (r j)

theorem isOpen_ballCoverAtom (c : ι → X) (r : ι → ℝ) (i : ι) :
    IsOpen (ballCoverAtom c r i) := by
  unfold ballCoverAtom
  exact isOpen_ball.sdiff (isClosed_biUnion_finset fun j _ => isClosed_closedBall)

theorem ballCoverAtom_pairwiseDisjoint (c : ι → X) (r : ι → ℝ) :
    Pairwise (Function.onFun Disjoint (ballCoverAtom c r)) := by
  intro i j hij
  rw [Function.onFun, Set.disjoint_left]
  intro x hxi hxj
  rcases lt_or_gt_of_ne hij with hii | hii
  · exact hxj.2 (mem_iUnion₂.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hii⟩,
      ball_subset_closedBall hxi.1⟩)
  · exact hxi.2 (mem_iUnion₂.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hii⟩,
      ball_subset_closedBall hxj.1⟩)

theorem frontier_ballCoverAtom_subset (c : ι → X) (r : ι → ℝ) (i : ι) :
    frontier (ballCoverAtom c r i) ⊆ ⋃ j, sphere (c j) (r j) := by
  let J := Finset.univ.filter (fun j => j < i)
  let S := ⋃ j ∈ J, closedBall (c j) (r j)
  change frontier (ball (c i) (r i) \ S) ⊆ _
  rw [sdiff_eq]
  refine (frontier_inter_subset _ _).trans ?_
  apply union_subset
  · exact inter_subset_left.trans (frontier_ball_subset_sphere.trans (subset_iUnion (fun j => sphere (c j) (r j)) i))
  · refine inter_subset_right.trans ?_
    rw [frontier_compl]
    refine (J.frontier_biUnion_subset (fun j => closedBall (c j) (r j))).trans ?_
    intro x hx
    obtain ⟨j, _, hj⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion.mpr ⟨j, frontier_closedBall_subset_sphere hj⟩

theorem iUnion_ball_sdiff_iUnion_ballCoverAtom_subset (c : ι → X) (r : ι → ℝ) :
    (⋃ j, ball (c j) (r j)) \ (⋃ i, ballCoverAtom c r i) ⊆ ⋃ j, sphere (c j) (r j) := by
  classical
  intro x hx
  by_contra h
  let J := Finset.univ.filter (fun j => x ∈ ball (c j) (r j))
  obtain ⟨j, hj⟩ := mem_iUnion.mp hx.1
  have hn : J.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  let i := J.min' hn
  have hi : i ∈ J := J.min'_mem hn
  apply hx.2
  refine mem_iUnion.mpr ⟨i, (Finset.mem_filter.mp hi).2, ?_⟩
  intro hxClosed
  obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.mp hxClosed
  have hl := (Finset.mem_filter.mp hk).2
  have hne : dist x (c k) ≠ r k := fun hh => h <| mem_iUnion.mpr ⟨k, hh⟩
  have hxOpen : x ∈ ball (c k) (r k) := lt_of_le_of_ne hxk hne
  exact (not_lt_of_ge (J.min'_le k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxOpen⟩))) hl

variable [MeasurableSpace X] [BorelSpace X]

/-- A finite cover on a compact metric space, or on any subset where the
balls already cover, can be perturbed so that its open atoms miss only a
null set and all atom frontiers together have linearly small neighborhoods. -/
theorem exists_thin_boundary_ballCoverAtoms (μ : Measure X) [IsFiniteMeasure μ]
    (c : ι → X) (lo hi : ι → ℝ) (hlo : ∀ i, lo i < hi i) :
    ∃ (r : ι → ℝ) (Q : ι → Set X) (D : ℝ),
      (∀ i, r i ∈ Ioo (lo i) (hi i)) ∧
      (∀ i, IsOpen (Q i) ∧ Q i ⊆ ball (c i) (r i)) ∧
      Pairwise (Function.onFun Disjoint Q) ∧
      μ ((⋃ i, ball (c i) (lo i)) \ ⋃ i, Q i) = 0 ∧
      0 ≤ D ∧ ∀ t > 0, μ (thickening t (⋃ i, frontier (Q i))) ≤ ENNReal.ofReal (D * t) := by
  classical
  choose r hr k hk hBand using fun i =>
    Manifold.exists_level_thin_bands μ (fun x => dist x (c i))
      (continuous_id.dist (continuous_const (y := c i))).measurable (hlo i)
  let Q := ballCoverAtom c r
  let B : ι → ℝ → Set X := fun i t => {x | |dist x (c i) - r i| < t}
  have hNull (i : ι) : μ (sphere (c i) (r i)) = 0 := by
    by_contra hne
    have ha : 0 < μ.real (sphere (c i) (r i)) :=
      ENNReal.toReal_pos hne (measure_ne_top μ _)
    let t := μ.real (sphere (c i) (r i)) / (2 * (k i + 1))
    have ht : 0 < t := div_pos ha (by have := hk i; positivity)
    have hsub : sphere (c i) (r i) ⊆ B i t := by
      intro x hx
      change dist x (c i) = r i at hx
      simp [B, hx, ht]
    have h := (measure_mono hsub).trans (hBand i t ht)
    have hh := (ENNReal.toReal_mono ENNReal.ofReal_ne_top h)
    rw [ENNReal.toReal_ofReal (mul_nonneg (hk i) ht.le)] at hh
    change μ.real (sphere (c i) (r i)) ≤ k i * t at hh
    have hEq : 2 * (k i + 1) * t = μ.real (sphere (c i) (r i)) := by
      dsimp [t]
      exact mul_div_cancel₀ _ (by have := hk i; positivity)
    nlinarith [mul_nonneg (hk i) ht.le]
  have hMiss : ((⋃ i, ball (c i) (lo i)) \ ⋃ i, Q i) ⊆ ⋃ i, sphere (c i) (r i) :=
    (sdiff_subset_sdiff_left (t := ⋃ i, Q i) (iUnion_mono fun i => ball_subset_ball (hr i).1.le)).trans
      (iUnion_ball_sdiff_iUnion_ballCoverAtom_subset c r)
  refine ⟨r, Q, ∑ i, k i, hr, fun i => ⟨isOpen_ballCoverAtom c r i, sdiff_subset⟩,
    ballCoverAtom_pairwiseDisjoint c r, measure_mono_null hMiss (measure_iUnion_null hNull),
    Finset.sum_nonneg (fun i _ => hk i), ?_⟩
  intro t ht
  have hThick : thickening t (⋃ i, frontier (Q i)) ⊆ ⋃ i, B i t := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := mem_thickening_iff.mp hx
    obtain ⟨i, hiy⟩ := mem_iUnion.mp hy
    obtain ⟨j, hj⟩ := mem_iUnion.mp ((frontier_ballCoverAtom_subset c r i) hiy)
    refine mem_iUnion.mpr ⟨j, ?_⟩
    change dist y (c j) = r j at hj
    change |dist x (c j) - r j| < t
    rw [← hj]
    exact (abs_dist_sub_le x y (c j)).trans_lt hxy
  calc
    μ (thickening t (⋃ i, frontier (Q i))) ≤ μ (⋃ i, B i t) := measure_mono hThick
    _ ≤ ∑' i, μ (B i t) := measure_iUnion_le _
    _ ≤ ∑' i, ENNReal.ofReal (k i * t) := tsum_le_tsum fun i => hBand i t ht
    _ = ENNReal.ofReal ((∑ i, k i) * t) := by
      rw [tsum_fintype, Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (hk i) ht.le]

/-- A compact set covered by small chart balls admits a finite disjoint open
cover up to a null set, subordinate to those chart neighborhoods. -/
theorem exists_compact_chart_atoms {J : Type*} (μ : Measure X) [IsFiniteMeasure μ]
    {K : Set X} (hK : IsCompact K) (c : J → X) (lo hi : J → ℝ) (V : J → Set X)
    (hCover : K ⊆ ⋃ j, ball (c j) (lo j))
    (hlo : ∀ j, lo j < hi j) (hV : ∀ j, ball (c j) (hi j) ⊆ V j) :
    ∃ (N : ℕ) (j : Fin N → J) (Q : Fin N → Set X) (D : ℝ),
      (∀ i, IsOpen (Q i) ∧ Q i ⊆ V (j i)) ∧
      Pairwise (Function.onFun Disjoint Q) ∧
      μ (K \ ⋃ i, Q i) = 0 ∧
      0 ≤ D ∧ ∀ t > 0, μ (thickening t (⋃ i, frontier (Q i))) ≤ ENNReal.ofReal (D * t) := by
  classical
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun j => ball (c j) (lo j))
    (fun _ => isOpen_ball) hCover
  let e : Fin s.card ≃ ↥s := s.equivFin.symm
  let j (i : Fin s.card) : J := e i
  have hs' : K ⊆ ⋃ i, ball (c (j i)) (lo (j i)) := by
    intro x hx
    obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.mp (hs hx)
    let i := e.symm ⟨k, hk⟩
    refine mem_iUnion.mpr ⟨i, ?_⟩
    simpa only [j, i, Equiv.apply_symm_apply] using hxk
  obtain ⟨r, Q, D, hr, hQ, hDisj, hNull, hD, hBand⟩ :=
    exists_thin_boundary_ballCoverAtoms μ (c ∘ j) (lo ∘ j) (hi ∘ j) (fun i => hlo (j i))
  refine ⟨s.card, j, Q, D, fun i => ⟨(hQ i).1, ?_⟩, hDisj, ?_, hD, hBand⟩
  · exact (hQ i).2.trans <| (ball_subset_ball (hr i).2.le).trans (hV (j i))
  · exact measure_mono_null (sdiff_subset_sdiff_left hs') hNull

end RenormalisationCLT.Pesin.Maldonado
