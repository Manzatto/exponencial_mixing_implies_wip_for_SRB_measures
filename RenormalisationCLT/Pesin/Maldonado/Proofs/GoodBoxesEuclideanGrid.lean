import RenormalisationCLT.Pesin.Maldonado.Proofs.GoodBoxesRectangles
import RenormalisationCLT.Pesin.Maldonado.Proofs.GoodBoxesShifting

/-! The shifting argument for the two coordinate blocks of a Lyapunov chart. -/

namespace RenormalisationCLT.Pesin.Maldonado

open Set Metric MeasureTheory
open scoped ENNReal

variable {du ds : ℕ}

local notation "Coordinates" => EuclideanSpace ℝ (Fin du) × EuclideanSpace ℝ (Fin ds)
local notation "Axes" => Fin du ⊕ Fin ds

/-- The coordinate projection corresponding to an unstable or centre-stable axis. -/
def euclideanGridCoordinate (i : Axes) (x : Coordinates) : ℝ :=
  Sum.elim (fun j => x.1 j) (fun j => x.2 j) i

/-- Each coordinate projection is nonexpanding in the chart metric. -/
theorem dist_euclideanGridCoordinate_le (i : Axes) (x y : Coordinates) :
    dist (euclideanGridCoordinate i x) (euclideanGridCoordinate i y) ≤ dist x y := by
  rw [Prod.dist_eq]
  cases i with
  | inl j => exact (PiLp.dist_apply_le x.1 y.1 j).trans (le_max_left _ _)
  | inr j => exact (PiLp.dist_apply_le x.2 y.2 j).trans (le_max_right _ _)

theorem continuous_euclideanGridCoordinate (i : Axes) :
    Continuous (euclideanGridCoordinate i) := by
  cases i with
  | inl j => exact (PiLp.continuous_apply 2 (fun _ : Fin du => ℝ) j).comp continuous_fst
  | inr j => exact (PiLp.continuous_apply 2 (fun _ : Fin ds => ℝ) j).comp continuous_snd

/-- The half-width on each axis. -/
def euclideanGridHalfWidth (ξ r : ℝ) (i : Axes) : ℝ :=
  Sum.elim (fun _ => ξ) (fun _ => r) i

/-- The midpoint of a grid cell in the two coordinate blocks. -/
def euclideanGridCentre (a : Axes → ℝ) (ξ r : ℝ) (k : Axes → ℤ) : Coordinates :=
  (WithLp.toLp 2 fun i => a (.inl i) + 2 * ξ * k (.inl i) + ξ,
    WithLp.toLp 2 fun j => a (.inr j) + 2 * r * k (.inr j) + r)

theorem coordinateGridCell_eq_euclideanRectangle
    (a : Axes → ℝ) (ξ r : ℝ) (k : Axes → ℤ) :
    coordinateGridCell euclideanGridCoordinate a (fun i => 2 * euclideanGridHalfWidth ξ r i) k =
      euclideanRectangle (euclideanGridCentre a ξ r k) ξ r := by
  have hScalar (x a q : ℝ) (k : ℤ) :
      x ∈ Ioo (a + 2 * q * k) (a + 2 * q * (k + 1 : ℤ)) ↔
        |x - (a + 2 * q * k + q)| < q := by
    rw [mem_Ioo, Int.cast_add, Int.cast_one, abs_lt]
    constructor <;> intro h <;> constructor <;> linarith only [h.1, h.2]
  ext x
  constructor
  · intro hx
    exact ⟨fun i => (hScalar _ _ _ _).mp (hx (.inl i)),
      fun j => (hScalar _ _ _ _).mp (hx (.inr j))⟩
  · rintro ⟨hu, hs⟩ i
    cases i with
    | inl j => exact (hScalar _ _ _ _).mpr (hu j)
    | inr j => exact (hScalar _ _ _ _).mpr (hs j)

theorem dist_lt_of_mem_coordinateGridCells
    (a : Axes → ℝ) {ξ r : ℝ} (hr : 0 < r) (hrξ : r ≤ ξ) (k : Axes → ℤ)
    {x y : Coordinates}
    (hx : x ∈ coordinateGridCell euclideanGridCoordinate a (fun i => 2 * euclideanGridHalfWidth ξ r i) k)
    (hy : y ∈ coordinateGridCell euclideanGridCoordinate a (fun i => 2 * euclideanGridHalfWidth ξ r i) k) :
    dist x y < 2 * Real.sqrt ((max du ds : ℕ) + 1) * ξ := by
  rw [coordinateGridCell_eq_euclideanRectangle] at hx hy
  let c := euclideanGridCentre a ξ r k
  have hx' := norm_sub_lt_of_mem_euclideanRectangle hr hrξ hx
  have hy' := norm_sub_lt_of_mem_euclideanRectangle hr hrξ hy
  rw [← dist_eq_norm] at hx' hy'
  have hxy := dist_triangle_right x y c
  linarith only [hxy, hx', hy']

/-- Quantitative cover by disjoint anisotropic rectangles. The reference
volume in each cell is its Euclidean Lebesgue volume, and the mass bound on
each boundary layer includes both sides of the boundary. -/
theorem exists_euclideanRectangle_cover (μ : Measure Coordinates) [IsFiniteMeasure μ]
    (A : Set Coordinates) (hA : IsOpen A) (hBdd : Bornology.IsBounded A)
    {s ξ r ε b : ℝ} (hs : 0 < s) (hsr : s < r) (hrξ : r ≤ ξ)
    (hε : 0 < ε) (hb : 0 ≤ b) :
    ∃ N : ℕ, ∃ c : Fin N → Coordinates,
      Pairwise (Function.onFun Disjoint fun i => euclideanRectangle (c i) ξ r) ∧
      (∀ i, euclideanRectangle (c i) ξ r ⊆ A ∧
        b ≤ μ.real (euclideanRectangle (c i) ξ r) ∧
        μ.real (thickening s (frontier (euclideanRectangle (c i) ξ r))) ≤
          ε * μ.real (euclideanRectangle (c i) ξ r)) ∧
      μ.real A - μ.real (thickening (2 * Real.sqrt ((max du ds : ℕ) + 1) * ξ) (frontier A)) -
        (1 + (2 : ℝ) ^ (du + ds) / ε) * (μ.real univ *
          (du * (s / (ξ - s)) + ds * (s / (r - s)))) -
        (volume.real A / ((2 * ξ) ^ du * (2 * r) ^ ds)) * b ≤
        ∑ i, μ.real (euclideanRectangle (c i) ξ r) := by
  classical
  let S : Axes → ℝ := euclideanGridHalfWidth ξ r
  let R := 2 * Real.sqrt ((max du ds : ℕ) + 1) * ξ
  have hr : 0 < r := hs.trans hsr
  have hξ : 0 < ξ := hr.trans_le hrξ
  have hS (i : Axes) : s < S i := by
    cases i
    · exact hsr.trans_le hrξ
    · exact hsr
  have hR : 0 < R := by dsimp [R]; positivity
  obtain ⟨q, _, hq⟩ := hBdd.subset_ball_lt 0 0
  let V : Measure Coordinates := volume.restrict A
  let _ : IsFiniteMeasure V :=
    isFiniteMeasure_restrict.mpr (hBdd.measure_lt_top (μ := volume)).ne
  have hBound (i : Axes) (x : Coordinates) (hx : x ∈ A) :
      euclideanGridCoordinate i x ∈ Icc (-q) q := by
    have h := (dist_euclideanGridCoordinate_le i x 0).trans_lt (mem_ball.mp (hq hx))
    have hZero : euclideanGridCoordinate i (0 : Coordinates) = 0 := by
      cases i <;> rfl
    rw [hZero, Real.dist_eq, sub_zero, abs_lt] at h
    exact ⟨h.1.le, h.2.le⟩
  have hV : V.real A = volume.real A := by
    rw [measureReal_def, measureReal_def, Measure.restrict_apply hA.measurableSet,
      inter_self]
  have hVol (a : Axes → ℝ) (k : Axes → ℤ)
      (h : coordinateGridCell euclideanGridCoordinate a (fun i => 2 * S i) k ⊆ A) :
      V.real (coordinateGridCell euclideanGridCoordinate a (fun i => 2 * S i) k) =
        (2 * ξ) ^ du * (2 * r) ^ ds := by
    have h' := coordinateGridCell_eq_euclideanRectangle a ξ r k
    rw [h'] at h ⊢
    rw [measureReal_def, Measure.restrict_apply (isOpen_euclideanRectangle _ _ _).measurableSet,
      inter_eq_left.mpr h, ← measureReal_def, volume_real_euclideanRectangle _ hξ.le hr.le]
  obtain ⟨a, K, hK, hMass⟩ := exists_pruned_coordinateGrid_cover μ V euclideanGridCoordinate
    dist_euclideanGridCoordinate_le continuous_euclideanGridCoordinate A hA
    S (fun _ => -q) (fun _ => q) hs hS hR hε hb (by positivity) hBound
    (fun x => (convex_ball x R).isPreconnected)
    (fun a k _ _ hx hy => dist_lt_of_mem_coordinateGridCells a hr hrξ k hx hy)
    (fun a k hk _ => hVol a k hk)
  let e : Fin K.card ≃ ↥K := K.equivFin.symm
  let c (i : Fin K.card) := euclideanGridCentre a ξ r (e i)
  have hEq (i : Fin K.card) :
      euclideanRectangle (c i) ξ r = coordinateGridCell euclideanGridCoordinate a
        (fun i => 2 * S i) (e i) := (coordinateGridCell_eq_euclideanRectangle _ _ _ _).symm
  refine ⟨K.card, c, ?_, fun i => by rw [hEq]; exact hK (e i) (e i).property, ?_⟩
  · intro i j hij
    rw [Function.onFun, hEq, hEq]
    refine coordinateGridCell_pairwiseDisjoint euclideanGridCoordinate a _ ?_ ?_
    · exact fun j => mul_pos two_pos (hs.trans (hS j))
    · exact fun h => hij (e.injective (Subtype.ext h))
  · simp only [hEq]
    rw [e.sum_comp (fun k : ↥K =>
      μ.real (coordinateGridCell euclideanGridCoordinate a (fun i => 2 * S i) k)),
      Finset.sum_coe_sort K (fun k =>
        μ.real (coordinateGridCell euclideanGridCoordinate a (fun i => 2 * S i) k))]
    have hSum : (∑ i : Axes, s / (S i - s)) = du * (s / (ξ - s)) + ds * (s / (r - s)) := by
      rw [Fintype.sum_sum_type]
      simp [S, euclideanGridHalfWidth, nsmul_eq_mul]
    simpa only [hV, Fintype.card_sum, Fintype.card_fin, hSum, R] using hMass

end RenormalisationCLT.Pesin.Maldonado
