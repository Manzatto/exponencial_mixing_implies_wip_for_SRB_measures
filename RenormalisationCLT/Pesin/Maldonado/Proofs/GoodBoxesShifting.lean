import RenormalisationCLT.Pesin.Maldonado.Proofs.GoodBoxesGrid
import RenormalisationCLT.Pesin.Maldonado.Proofs.GoodBoxesPruning
import Mathlib.Topology.Connected.Clopen

/-! Finite grid covers and whole-boundary pruning for the shifting argument. -/

namespace RenormalisationCLT.Pesin.Maldonado

open Set Metric MeasureTheory

variable {X ι : Type*} [PseudoMetricSpace X] [Fintype ι]

theorem ball_subset_of_notMem_thickening_frontier
    {A : Set X} (hA : IsOpen A) {x : X} (hx : x ∈ A) {R : ℝ} (hR : 0 < R)
    (hConn : IsPreconnected (ball x R)) (hFar : x ∉ thickening R (frontier A)) :
    ball x R ⊆ A := by
  have hDisj : Disjoint (frontier A) (ball x R) := by
    rw [Set.disjoint_left]
    intro y hy hxy
    exact hFar (mem_thickening_iff.mpr ⟨y, hy, by simpa only [dist_comm] using (mem_ball.mp hxy)⟩)
  let _ : PreconnectedSpace (ball x R) := isPreconnected_iff_preconnectedSpace.mp hConn
  have hClopen := isClopen_preimage_val hA hDisj
  have hFull := hClopen.eq_univ ⟨⟨x, mem_ball_self hR⟩, hx⟩
  intro y hy
  have h : (⟨y, hy⟩ : ball x R) ∈ (Subtype.val ⁻¹' A : Set (ball x R)) := by
    rw [hFull]
    exact mem_univ _
  exact h

omit [PseudoMetricSpace X] [Fintype ι] in
/-- A cell's index is the coordinatewise floor on its interior. -/
theorem floor_eq_of_mem_coordinateGridCell {f : ι → X → ℝ} {a p : ι → ℝ}
    (hp : ∀ i, 0 < p i) {k : ι → ℤ} {x : X} (hx : x ∈ coordinateGridCell f a p k) (i : ι) :
    ⌊(f i x - a i) / p i⌋ = k i := by
  apply Int.floor_eq_iff.mpr
  refine ⟨(le_div_iff₀ (hp i)).mpr ?_, (div_lt_iff₀ (hp i)).mpr ?_⟩
  · linarith only [(hx i).1]
  · have h := (hx i).2
    rw [Int.cast_add, Int.cast_one] at h
    linarith only [h]

/-- Cells of bounded diameter contained in an open bounded region cover
its interior, up to a boundary layer and the grid hyperplanes. -/
theorem exists_finite_coordinateGrid_cover (f : ι → X → ℝ) (a p L U : ι → ℝ)
    (A : Set X) (hA : IsOpen A) (hBdd : ∀ i x, x ∈ A → f i x ∈ Icc (L i) (U i))
    (hp : ∀ i, 0 < p i) {R : ℝ} (hR : 0 < R) (hConn : ∀ x : X, IsPreconnected (ball x R))
    (hSize : ∀ k x y, x ∈ coordinateGridCell f a p k → y ∈ coordinateGridCell f a p k →
      dist x y < R) :
    ∃ K : Finset (ι → ℤ),
      (∀ k ∈ K, (coordinateGridCell f a p k).Nonempty ∧ coordinateGridCell f a p k ⊆ A) ∧
      A ⊆ (⋃ k ∈ K, coordinateGridCell f a p k) ∪
        (thickening R (frontier A) ∪ coordinateGridWalls f a p) := by
  classical
  let K₀ := Fintype.piFinset fun i => Finset.Icc
    ⌊(L i - a i) / p i⌋ ⌊(U i - a i) / p i⌋
  let K := K₀.filter fun k => (coordinateGridCell f a p k).Nonempty ∧
    coordinateGridCell f a p k ⊆ A
  refine ⟨K, fun k hk => (Finset.mem_filter.mp hk).2, ?_⟩
  intro x hx
  by_cases he : x ∈ thickening R (frontier A) ∪ coordinateGridWalls f a p
  · exact Or.inr he
  have hFar : x ∉ thickening R (frontier A) := fun h => he (Or.inl h)
  have hOff : x ∉ coordinateGridWalls f a p := fun h => he (Or.inr h)
  obtain ⟨k, hk⟩ := exists_mem_coordinateGridCell_of_notMem_walls f a p hp hOff
  have hk₀ : k ∈ K₀ := by
    refine Fintype.mem_piFinset.mpr fun i => ?_
    rw [Finset.mem_Icc, ← floor_eq_of_mem_coordinateGridCell hp hk i]
    exact ⟨Int.floor_mono (div_le_div_of_nonneg_right
      (sub_le_sub_right (hBdd i x hx).1 _) (hp i).le),
      Int.floor_mono (div_le_div_of_nonneg_right (sub_le_sub_right (hBdd i x hx).2 _) (hp i).le)⟩
  have hkA : coordinateGridCell f a p k ⊆ A := by
    refine Subset.trans ?_ (ball_subset_of_notMem_thickening_frontier hA hx hR (hConn x) hFar)
    exact fun y hy => hSize k y x hy hk
  exact Or.inl <| mem_iUnion₂.mpr ⟨k, Finset.mem_filter.mpr ⟨hk₀, ⟨x, hk⟩, hkA⟩, hk⟩

variable [MeasurableSpace X] [BorelSpace X]

/-- Quantitative shifting and pruning in a bounded open region. The boundary
test uses the whole layer of each cell. The reference volume is supplied
by the common volume of the grid cells. -/
theorem exists_pruned_coordinateGrid_cover
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (f : ι → X → ℝ) (hf : ∀ i x y, dist (f i x) (f i y) ≤ dist x y)
    (hfc : ∀ i, Continuous (f i)) (A : Set X) (hA : IsOpen A)
    (S L U : ι → ℝ) {s R ε b v : ℝ}
    (hs : 0 < s) (hS : ∀ i, s < S i) (hR : 0 < R) (hε : 0 < ε) (hb : 0 ≤ b) (hv : 0 < v)
    (hBdd : ∀ i x, x ∈ A → f i x ∈ Icc (L i) (U i))
    (hConn : ∀ x : X, IsPreconnected (ball x R))
    (hSize : ∀ a k x y, x ∈ coordinateGridCell f a (fun i => 2 * S i) k →
      y ∈ coordinateGridCell f a (fun i => 2 * S i) k → dist x y < R)
    (hVol : ∀ a k, coordinateGridCell f a (fun i => 2 * S i) k ⊆ A →
      (coordinateGridCell f a (fun i => 2 * S i) k).Nonempty →
      ν.real (coordinateGridCell f a (fun i => 2 * S i) k) = v) :
    ∃ (a : ι → ℝ) (K : Finset (ι → ℤ)),
      (∀ k ∈ K, coordinateGridCell f a (fun i => 2 * S i) k ⊆ A ∧
        b ≤ μ.real (coordinateGridCell f a (fun i => 2 * S i) k) ∧
        μ.real (thickening s (frontier (coordinateGridCell f a (fun i => 2 * S i) k))) ≤
          ε * μ.real (coordinateGridCell f a (fun i => 2 * S i) k)) ∧
      μ.real A - μ.real (thickening R (frontier A)) -
        (1 + (2 : ℝ) ^ Fintype.card ι / ε) * (μ.real univ * ∑ i, s / (S i - s)) -
        (ν.real A / v) * b ≤ ∑ k ∈ K, μ.real (coordinateGridCell f a (fun i => 2 * S i) k) := by
  obtain ⟨a, ha⟩ := exists_coordinateGridBands_measure_le μ f (fun i => (hfc i).measurable) S hs hS
  let p (i : ι) := 2 * S i
  let C := coordinateGridCell f a p
  let B (k : ι → ℤ) := thickening s (frontier (C k))
  let H := coordinateGridBands f a p s
  let m := μ.real univ * ∑ i, s / (S i - s)
  have hp : ∀ i, 0 < p i := fun i => mul_pos two_pos (hs.trans (hS i))
  obtain ⟨K, hk, hCover⟩ :=
    exists_finite_coordinateGrid_cover f a p L U A hA hBdd hp hR hConn (hSize a)
  have hDisj : (K : Set (ι → ℤ)).PairwiseDisjoint C :=
    (coordinateGridCell_pairwiseDisjoint f a p hp).set_pairwise _
  have hOp (k : ι → ℤ) : MeasurableSet (C k) :=
    (isOpen_coordinateGridCell f hfc a p k).measurableSet
  have hUnion : μ.real (⋃ k ∈ K, C k) = ∑ k ∈ K, μ.real (C k) :=
    measureReal_biUnion_finset hDisj (fun k _ => hOp k)
  have hCover' : μ.real A ≤ (∑ k ∈ K, μ.real (C k)) +
      (μ.real (thickening R (frontier A)) + m) := by
    calc
      _ ≤ μ.real ((⋃ k ∈ K, C k) ∪ (thickening R (frontier A) ∪ H)) :=
        measureReal_mono (hCover.trans (union_subset_union_right _
          (union_subset_union_right _ (walls_subset_coordinateGridBands f a p hs))))
      _ ≤ _ := by
        rw [← hUnion]
        exact (measureReal_union_le _ _).trans <| add_le_add_right
          ((measureReal_union_le _ _).trans (add_le_add_right ha _)) _
  have hBandSum : (∑ k ∈ K, μ.real (B k)) ≤ (2 : ℝ) ^ Fintype.card ι * m :=
    (sum_measureReal_thickening_frontier_coordinateGridCell_le μ f hf hfc a p hs
      (fun i => mul_le_mul_of_nonneg_left (hS i).le two_pos.le) K).trans
        (mul_le_mul_of_nonneg_left ha (by positivity))
  have hCard := card_cells_le_of_reference_volume ν K C A hDisj (fun k _ => hOp k)
    (iUnion₂_subset fun k h => (hk k h).2) hv (fun k hk' => hVol a k (hk k hk').2 (hk k hk').1)
  have hCost := mul_le_mul_of_nonneg_right hCard hb
  obtain ⟨K', hK', hKCell, hMass⟩ := exists_cells_pruned_of_sum_le μ K C B hε hb hBandSum
  refine ⟨a, K', fun k hx => ⟨(hk k (hK' hx)).2, (hKCell k hx).2, (hKCell k hx).1⟩, ?_⟩
  rw [add_mul, one_mul, div_mul_eq_mul_div]
  change μ.real A - μ.real (thickening R (frontier A)) -
    (m + (2 : ℝ) ^ Fintype.card ι * m / ε) -
    ν.real A / v * b ≤ ∑ k ∈ K', μ.real (C k)
  linarith only [hCover', hMass, hCost]

end RenormalisationCLT.Pesin.Maldonado
