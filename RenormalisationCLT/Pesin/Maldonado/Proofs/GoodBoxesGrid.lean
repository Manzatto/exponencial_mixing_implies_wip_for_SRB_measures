import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Algebra.Order.Floor.Ring

/-! Periodic grids and selection of a translate with small boundary mass. -/

namespace RenormalisationCLT.Pesin.Maldonado

open Set Metric MeasureTheory
open scoped ENNReal

/-- The neighborhoods of radius `s` around the grid points `a + p * k`. -/
def periodicGridBand (p a s : ℝ) : Set ℝ :=
  ⋃ k : ℤ, ball (a + p * k) s

theorem isOpen_periodicGridBand (p a s : ℝ) : IsOpen (periodicGridBand p a s) :=
  isOpen_iUnion fun _ => isOpen_ball

private theorem translated_centres_separate {p : ℝ} (hp : 0 < p) {n : ℕ}
    {i j : Fin n} (hij : i ≠ j) (k l : ℤ) :
    p / n ≤ dist (p / n * (i : ℕ) + p * k) (p / n * (j : ℕ) + p * l) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
  have hd : 0 < p / n := div_pos hp hn
  have hDiff : (i : ℤ) + (n : ℤ) * k - ((j : ℤ) + (n : ℤ) * l) ≠ 0 := by
    intro h
    apply hij
    apply Fin.ext
    have hi : (0 : ℤ) ≤ (i : ℕ) := Int.natCast_nonneg _
    have hj : (0 : ℤ) ≤ (j : ℕ) := Int.natCast_nonneg _
    have hni : ((i : ℕ) : ℤ) < (n : ℤ) := by exact_mod_cast i.isLt
    have hnj : ((j : ℕ) : ℤ) < (n : ℤ) := by exact_mod_cast j.isLt
    have hz : ((i : ℕ) : ℤ) + (n : ℤ) * k = ((j : ℕ) : ℤ) + (n : ℤ) * l := sub_eq_zero.mp h
    have he := congrArg (fun t : ℤ => t % (n : ℤ)) hz
    simp only [Int.mul_emod_right, Int.add_emod, add_zero, Int.emod_emod] at he
    exact_mod_cast (show ((i : ℕ) : ℤ) = ((j : ℕ) : ℤ) from
      (Int.emod_eq_of_lt hi hni) ▸ ((Int.emod_eq_of_lt hj hnj) ▸ he))
  have hm : (1 : ℤ) ≤ |(i : ℤ) + (n : ℤ) * k - ((j : ℤ) + (n : ℤ) * l)| :=
    Int.add_one_le_iff.mpr (abs_pos.mpr hDiff)
  have hm' : (1 : ℝ) ≤ |((i : ℕ) : ℝ) + (n : ℝ) * k - (((j : ℕ) : ℝ) + (n : ℝ) * l)| := by
    exact_mod_cast hm
  rw [Real.dist_eq, show p / ↑n * ↑(i : ℕ) + p * ↑k - (p / ↑n * ↑(j : ℕ) + p * ↑l) =
      (p / n) * (↑(i : ℕ) + (n : ℝ) * k - (↑(j : ℕ) + (n : ℝ) * l)) by
      field_simp, abs_mul, abs_of_pos hd]
  exact le_mul_of_one_le_right hd.le hm'

/-- Among `n` equally spaced grid translations, one has a boundary band with
mass at most `1 / n` times the total mass. -/
theorem exists_grid_translate_small_band (ν : Measure ℝ) [IsFiniteMeasure ν] {p s : ℝ}
    (hp : 0 < p) {n : ℕ} (hn : 0 < n) (hs : 2 * s ≤ p / n) :
    ∃ a : ℝ, ν.real (periodicGridBand p a s) ≤ ν.real univ / n := by
  classical
  let H (i : Fin n) := periodicGridBand p (p / n * (i : ℕ)) s
  have hdisj : Pairwise (Function.onFun Disjoint H) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    intro x hxi hxj
    obtain ⟨k, hk⟩ := mem_iUnion.mp hxi
    obtain ⟨l, hl⟩ := mem_iUnion.mp hxj
    have hsep := hs.trans (translated_centres_separate hp hij k l)
    exact (Set.disjoint_left.mp (ball_disjoint_ball (by linarith)) hk hl)
  have hsum : (∑ i : Fin n, ν.real (H i)) ≤ ν.real univ := by
    rw [← measureReal_iUnion_fintype hdisj (fun i => (isOpen_periodicGridBand _ _ _).measurableSet)]
    exact measureReal_mono (subset_univ _)
  by_contra! h
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hlt := Finset.sum_lt_sum_of_nonempty (s := Finset.univ)
    (f := fun _ : Fin n => ν.real univ / n) (g := fun i => ν.real (H i))
    (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) (fun i _ => h (p / n * (i : ℕ)))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_div_cancel₀ _ hn'.ne'] at hlt
  exact (not_lt_of_ge hsum) hlt

/-- The scalar estimate for the shifting argument, with period `2 * S`. -/
theorem exists_periodicGridBand_measure_le (ν : Measure ℝ) [IsFiniteMeasure ν]
    {S s : ℝ} (hs : 0 < s) (hS : s < S) :
    ∃ a : ℝ, ν.real (periodicGridBand (2 * S) a s) ≤ ν.real univ * (s / (S - s)) := by
  let n := ⌊S / s⌋₊
  have hOne : 1 ≤ S / s := (one_le_div hs).mpr hS.le
  have hn : 0 < n := Nat.floor_pos.mpr hOne
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hnle := Nat.floor_le (show 0 ≤ S / s from zero_le_one.trans hOne)
  have hstep : 2 * s ≤ (2 * S) / n := by
    have h := (le_div_iff₀ hs).mp hnle
    apply (le_div_iff₀ hn').mpr
    nlinarith only [h]
  obtain ⟨a, ha⟩ := exists_grid_translate_small_band ν (by linarith) hn hstep
  refine ⟨a, ha.trans ?_⟩
  rw [div_eq_mul_inv _ (n : ℝ)]
  apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
  rw [← one_div, div_le_div_iff₀ hn' (sub_pos.mpr hS)]
  have h := (div_lt_iff₀ hs).mp (Nat.lt_floor_add_one (S / s))
  nlinarith only [h]


section CoordinateGrid

variable {X ι : Type*}

/-- An open cell in the grid specified by coordinate maps, shifts and periods. -/
def coordinateGridCell (f : ι → X → ℝ) (a p : ι → ℝ) (k : ι → ℤ) : Set X :=
  {x | ∀ i, f i x ∈ Ioo (a i + p i * k i) (a i + p i * (k i + 1 : ℤ))}

/-- The union of grid hyperplanes. -/
def coordinateGridWalls (f : ι → X → ℝ) (a p : ι → ℝ) : Set X :=
  ⋃ i, ⋃ z : ℤ, f i ⁻¹' {a i + p i * z}

/-- The union of coordinate bands around the grid hyperplanes. -/
def coordinateGridBands (f : ι → X → ℝ) (a p : ι → ℝ) (s : ℝ) : Set X :=
  ⋃ i, f i ⁻¹' periodicGridBand (p i) (a i) s

theorem isOpen_coordinateGridCell [TopologicalSpace X] [Finite ι] (f : ι → X → ℝ)
    (hf : ∀ i, Continuous (f i)) (a p : ι → ℝ) (k : ι → ℤ) :
    IsOpen (coordinateGridCell f a p k) := by
  have h : coordinateGridCell f a p k =
      ⋂ i, f i ⁻¹' Ioo (a i + p i * k i) (a i + p i * (k i + 1 : ℤ)) := by
    ext x
    simp [coordinateGridCell]
  rw [h]
  exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (hf i)

theorem coordinateGridCell_pairwiseDisjoint (f : ι → X → ℝ) (a p : ι → ℝ)
    (hp : ∀ i, 0 < p i) :
    Pairwise (Function.onFun Disjoint (coordinateGridCell f a p)) := by
  classical
  intro k j hkj
  rw [Function.onFun, Set.disjoint_left]
  intro x hx hy
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hkj
  have hsep {m n : ℤ} (hmn : m < n) :
      a i + p i * (m + 1 : ℤ) ≤ a i + p i * n := by
    apply add_le_add_right
    apply mul_le_mul_of_nonneg_left _ (hp i).le
    exact_mod_cast Int.add_one_le_iff.mpr hmn
  rcases lt_or_gt_of_ne hi with h | h
  · exact (not_lt_of_ge ((hsep h).trans (hy i).1.le)) (hx i).2
  · exact (not_lt_of_ge ((hsep h).trans (hx i).1.le)) (hy i).2

theorem exists_mem_coordinateGridCell_of_notMem_walls (f : ι → X → ℝ) (a p : ι → ℝ)
    (hp : ∀ i, 0 < p i) {x : X} (hx : x ∉ coordinateGridWalls f a p) :
    ∃ k, x ∈ coordinateGridCell f a p k := by
  let k (i : ι) : ℤ := ⌊(f i x - a i) / p i⌋
  refine ⟨k, fun i => ⟨?_, ?_⟩⟩
  · have hk : (k i : ℝ) ≤ (f i x - a i) / p i := Int.floor_le _
    have h := (le_div_iff₀ (hp i)).mp hk
    have h' : a i + p i * k i ≤ f i x := by linarith
    exact lt_of_le_of_ne h' fun he =>
      hx (mem_iUnion₂.mpr ⟨i, k i, Set.mem_singleton_iff.mpr he.symm⟩)
  · have h := (div_lt_iff₀ (hp i)).mp (Int.lt_floor_add_one ((f i x - a i) / p i))
    change f i x < a i + p i * (k i + 1 : ℤ)
    rw [Int.cast_add, Int.cast_one]
    change f i x - a i < ((k i : ℝ) + 1) * p i at h
    linarith only [h]

theorem frontier_coordinateGridCell_subset_walls [TopologicalSpace X] [Finite ι]
    (f : ι → X → ℝ) (hf : ∀ i, Continuous (f i)) (a p : ι → ℝ) (k : ι → ℤ) :
    frontier (coordinateGridCell f a p k) ⊆ coordinateGridWalls f a p := by
  intro x hx
  by_contra hw
  apply hx.2
  rw [(isOpen_coordinateGridCell f hf a p k).interior_eq]
  intro i
  let I := Icc (a i + p i * k i) (a i + p i * (k i + 1 : ℤ))
  have hc : closure (coordinateGridCell f a p k) ⊆ f i ⁻¹' I :=
    closure_minimal (fun y hy => Ioo_subset_Icc_self (hy i)) (isClosed_Icc.preimage (hf i))
  refine ⟨lt_of_le_of_ne (hc hx.1).1 ?_, lt_of_le_of_ne (hc hx.1).2 ?_⟩
  · intro h
    exact hw (mem_iUnion₂.mpr ⟨i, k i, Set.mem_singleton_iff.mpr h.symm⟩)
  · intro h
    exact hw (mem_iUnion₂.mpr ⟨i, k i + 1, Set.mem_singleton_iff.mpr h⟩)

theorem walls_subset_coordinateGridBands (f : ι → X → ℝ) (a p : ι → ℝ)
    {s : ℝ} (hs : 0 < s) :
    coordinateGridWalls f a p ⊆ coordinateGridBands f a p s := by
  intro x hx
  obtain ⟨i, z, hz⟩ := mem_iUnion₂.mp hx
  change f i x = a i + p i * z at hz
  exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨z, by rw [hz]; exact mem_ball_self hs⟩⟩

theorem thickening_coordinateGridWalls_subset_bands [PseudoMetricSpace X]
    (f : ι → X → ℝ) (hf : ∀ i x y, dist (f i x) (f i y) ≤ dist x y)
    (a p : ι → ℝ) (s : ℝ) :
    thickening s (coordinateGridWalls f a p) ⊆ coordinateGridBands f a p s := by
  intro x hx
  obtain ⟨y, hy, hxy⟩ := mem_thickening_iff.mp hx
  obtain ⟨i, z, hz⟩ := mem_iUnion₂.mp hy
  change f i y = a i + p i * z at hz
  exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨z, by
    rw [mem_ball, ← hz]
    exact (hf i x y).trans_lt hxy⟩⟩

/-- One can simultaneously choose a shift in each direction, with the total
boundary band mass bounded by the sum of the scalar bounds. -/
theorem exists_coordinateGridBands_measure_le [MeasurableSpace X] [Fintype ι]
    (μ : Measure X) [IsFiniteMeasure μ] (f : ι → X → ℝ) (hf : ∀ i, Measurable (f i))
    (S : ι → ℝ) {s : ℝ} (hs : 0 < s) (hS : ∀ i, s < S i) :
    ∃ a : ι → ℝ, μ.real (coordinateGridBands f a (fun i => 2 * S i) s) ≤
      μ.real univ * ∑ i, s / (S i - s) := by
  classical
  choose a ha using fun i => exists_periodicGridBand_measure_le (μ.map (f i)) hs (hS i)
  refine ⟨a, ?_⟩
  rw [Finset.mul_sum]
  refine (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun i _ => ?_)
  have h := ha i
  simpa only [measureReal_def, Measure.map_apply (hf i) (isOpen_periodicGridBand _ _ _).measurableSet,
    Measure.map_apply (hf i) MeasurableSet.univ, preimage_univ] using h

/-- A finite coloring separating adjacent cells. -/
def coordinateGridColor (k : ι → ℤ) (i : ι) : Fin 2 :=
  ⟨(k i % 2).toNat, by
    have hlo := Int.emod_nonneg (k i) (by decide : (2 : ℤ) ≠ 0)
    have hhi := Int.emod_lt_of_pos (k i) (by decide : (0 : ℤ) < 2)
    omega⟩

private theorem add_two_le_of_lt_same_parity {k j : ι → ℤ} {i : ι}
    (h : coordinateGridColor k = coordinateGridColor j) (hij : k i < j i) :
    k i + 2 ≤ j i := by
  have he := congrArg (fun t : ι → Fin 2 => (t i).val) h
  change (k i % 2).toNat = (j i % 2).toNat at he
  omega

private theorem thickening_frontier_coordinateGridCell_subset_expanded
    [PseudoMetricSpace X] [Finite ι]
    (f : ι → X → ℝ) (hf : ∀ i x y, dist (f i x) (f i y) ≤ dist x y)
    (hfc : ∀ i, Continuous (f i)) (a p : ι → ℝ) (k : ι → ℤ) (s : ℝ) :
    thickening s (frontier (coordinateGridCell f a p k)) ⊆
      {x | ∀ i, a i + p i * k i - s < f i x ∧ f i x < a i + p i * (k i + 1 : ℤ) + s} := by
  intro x hx i
  obtain ⟨y, hy, hxy⟩ := mem_thickening_iff.mp hx
  have hc : closure (coordinateGridCell f a p k) ⊆
      f i ⁻¹' Icc (a i + p i * k i) (a i + p i * (k i + 1 : ℤ)) :=
    closure_minimal (fun z hz => Ioo_subset_Icc_self (hz i)) (isClosed_Icc.preimage (hfc i))
  have h := hc hy.1
  have hd := (hf i x y).trans_lt hxy
  rw [Real.dist_eq, abs_lt] at hd
  exact ⟨by linarith only [h.1, hd.1], by linarith only [h.2, hd.2]⟩

/-- Exterior portions of boundary layers may overlap across neighboring
cells. Cells of the same color have disjoint full boundary layers. -/
theorem disjoint_thickening_frontier_coordinateGridCell_of_color
    [PseudoMetricSpace X] [Finite ι]
    (f : ι → X → ℝ) (hf : ∀ i x y, dist (f i x) (f i y) ≤ dist x y)
    (hfc : ∀ i, Continuous (f i)) (a p : ι → ℝ) {s : ℝ}
    (hs : 0 < s) (hp : ∀ i, 2 * s ≤ p i)
    {k j : ι → ℤ} (hkj : k ≠ j) (hColor : coordinateGridColor k = coordinateGridColor j) :
    Disjoint (thickening s (frontier (coordinateGridCell f a p k)))
      (thickening s (frontier (coordinateGridCell f a p j))) := by
  rw [Set.disjoint_left]
  intro x hx hy
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hkj
  have hx' := thickening_frontier_coordinateGridCell_subset_expanded f hf hfc a p k s hx i
  have hy' := thickening_frontier_coordinateGridCell_subset_expanded f hf hfc a p j s hy i
  have hSep {m n : ℤ} (hmn : m + 2 ≤ n) :
      a i + p i * (m + 1 : ℤ) + s ≤ a i + p i * n - s := by
    have hpos : 0 ≤ p i := (by linarith only [hs] : 0 ≤ 2 * s).trans (hp i)
    have h' : ((m : ℝ) + 2) ≤ n := by exact_mod_cast hmn
    have h'' := mul_le_mul_of_nonneg_left h' hpos
    rw [Int.cast_add, Int.cast_one]
    linarith only [h'', hp i]
  rcases lt_or_gt_of_ne hi with h | h
  · have h' := hSep (add_two_le_of_lt_same_parity hColor h)
    exact (not_lt_of_ge (h'.trans hy'.1.le)) hx'.2
  · have h' := hSep (add_two_le_of_lt_same_parity hColor.symm h)
    exact (not_lt_of_ge (h'.trans hx'.1.le)) hy'.2

/-- The sum of the full boundary-layer masses is at most the number of
colors times the mass of the union of bands. -/
theorem sum_measureReal_thickening_frontier_coordinateGridCell_le
    [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X] [Fintype ι]
    (μ : Measure X) [IsFiniteMeasure μ]
    (f : ι → X → ℝ) (hf : ∀ i x y, dist (f i x) (f i y) ≤ dist x y)
    (hfc : ∀ i, Continuous (f i)) (a p : ι → ℝ) {s : ℝ}
    (hs : 0 < s) (hp : ∀ i, 2 * s ≤ p i) (K : Finset (ι → ℤ)) :
    (∑ k ∈ K, μ.real (thickening s (frontier (coordinateGridCell f a p k)))) ≤
      (2 : ℝ) ^ Fintype.card ι * μ.real (coordinateGridBands f a p s) := by
  classical
  let H (k : ι → ℤ) := thickening s (frontier (coordinateGridCell f a p k))
  let color := @coordinateGridColor ι
  have hBand (k : ι → ℤ) : H k ⊆ coordinateGridBands f a p s :=
    (thickening_subset_of_subset s (frontier_coordinateGridCell_subset_walls f hfc a p k)).trans
      (thickening_coordinateGridWalls_subset_bands f hf a p s)
  change (∑ k ∈ K, μ.real (H k)) ≤ _
  have hColor : ∀ k ∈ K, color k ∈ (Finset.univ : Finset (ι → Fin 2)) :=
    fun _ _ => Finset.mem_univ _
  rw [← Finset.sum_fiberwise_of_maps_to hColor]
  calc
    _ ≤ ∑ _c : ι → Fin 2, μ.real (coordinateGridBands f a p s) := by
      apply Finset.sum_le_sum
      intro c _
      let Kc := K.filter fun k => color k = c
      have hc : (Kc : Set (ι → ℤ)).PairwiseDisjoint H := by
        intro k hk j hj hkj
        exact disjoint_thickening_frontier_coordinateGridCell_of_color f hf hfc a p hs hp hkj
          ((Finset.mem_filter.mp hk).2.trans (Finset.mem_filter.mp hj).2.symm)
      change (∑ k ∈ Kc, μ.real (H k)) ≤ _
      rw [← measureReal_biUnion_finset hc (fun _ _ => isOpen_thickening.measurableSet)]
      exact measureReal_mono (iUnion₂_subset fun k _ => hBand k)
    _ = _ := by simp [nsmul_eq_mul]

end CoordinateGrid

end RenormalisationCLT.Pesin.Maldonado
