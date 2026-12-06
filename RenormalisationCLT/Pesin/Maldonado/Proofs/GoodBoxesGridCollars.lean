import RenormalisationCLT.Pesin.Maldonado.Proofs.GoodBoxesEuclideanGrid
import RenormalisationCLT.Pesin.Maldonado.Proofs.GoodBoxesRecentering

open Set Metric MeasureTheory

namespace RenormalisationCLT.Pesin.Maldonado

variable {du ds : ℕ}

local notation "Coordinates" => EuclideanSpace ℝ (Fin du) × EuclideanSpace ℝ (Fin ds)

/-- Remove precisely the grid cells whose whole boundary band is not in the
coarse atom. Each discarded cell lies in a larger band around the coarse
frontier. This accounts for the restriction of the measure in the fine grid. -/
theorem exists_euclideanRectangle_subfamily_with_collar
    (μ : Measure Coordinates) [IsFiniteMeasure μ] {N : ℕ} (c : Fin N → Coordinates)
    {U : Set Coordinates} (hU : IsOpen U)
    {s u v : ℝ} (hs : 0 < s) (hv : 0 < v) (hvu : v ≤ u)
    (hsub : ∀ i, euclideanRectangle (c i) u v ⊆ U)
    (hDisj : Pairwise (Function.onFun Disjoint (fun i => euclideanRectangle (c i) u v))) :
    ∃ K : Finset (Fin N),
      (∀ i ∈ K, thickening s (frontier (euclideanRectangle (c i) u v)) ⊆ U) ∧
      (∑ i, μ.real (euclideanRectangle (c i) u v)) -
        μ.real (thickening (s + 2 * Real.sqrt ((max du ds : ℕ) + 1) * u) (frontier U)) ≤
        ∑ i ∈ K, μ.real (euclideanRectangle (c i) u v) := by
  classical
  let C (i : Fin N) := euclideanRectangle (c i) u v
  let keep (i : Fin N) := thickening s (frontier (C i)) ⊆ U
  let K := Finset.univ.filter keep
  let J := Finset.univ.filter fun i => ¬ keep i
  let D := 2 * Real.sqrt ((max du ds : ℕ) + 1) * u
  have hu := hv.trans_le hvu
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hSize (i : Fin N) {x : Coordinates} (hx : x ∈ C i) :
      ∀ y ∈ closure (C i), dist y x ≤ D := by
    apply closure_minimal ?_ (isClosed_le (continuous_id.dist continuous_const) continuous_const)
    intro y hy
    have hx' := norm_sub_lt_of_mem_euclideanRectangle hv hvu hx
    have hy' := norm_sub_lt_of_mem_euclideanRectangle hv hvu hy
    rw [← dist_eq_norm] at hx' hy'
    exact (dist_triangle_right y x (c i)).trans (by dsimp [D]; linarith)
  have hBad (i : Fin N) (hi : i ∈ J) : C i ⊆ thickening (s + D) (frontier U) := by
    intro x hx
    by_contra hx'
    have hBand :=
      thickening_cell_subset_of_interior hU (hsub i hx) hs hD (hSize i hx) hx'
    exact (Finset.mem_filter.mp hi).2
      ((thickening_subset_of_subset s (frontier_subset_closure : frontier (C i) ⊆ _)).trans hBand)
  have hLoss : (∑ i ∈ J, μ.real (C i)) ≤ μ.real (thickening (s + D) (frontier U)) := by
    rw [← measureReal_biUnion_finset (hDisj.set_pairwise _) (fun i _ =>
      (isOpen_euclideanRectangle (c i) u v).measurableSet)]
    exact measureReal_mono (iUnion₂_subset hBad)
  refine ⟨K, fun i hi => (Finset.mem_filter.mp hi).2, ?_⟩
  have hSplit : (∑ i ∈ K, μ.real (C i)) + (∑ i ∈ J, μ.real (C i)) = ∑ i, μ.real (C i) :=
    Finset.sum_filter_add_sum_filter_not Finset.univ keep _
  change (∑ i, μ.real (C i)) - μ.real (thickening (s + D) (frontier U)) ≤ _
  linarith only [hLoss, hSplit]

/-- The full shifting construction with a collar in the old chart. The
loss from demanding the collar is paid at the same coarse frontier as the
loss from keeping only rectangles contained in the old chart domain. -/
theorem exists_collared_euclideanRectangle_cover
    (μ : Measure Coordinates) [IsFiniteMeasure μ]
    (U : Set Coordinates) (hU : IsOpen U) (hBdd : Bornology.IsBounded U)
    {s u v ε b : ℝ} (hs : 0 < s) (hsv : s < v) (hvu : v ≤ u) (hε : 0 < ε) (hb : 0 ≤ b) :
    ∃ N : ℕ, ∃ c : Fin N → Coordinates,
      Pairwise (Function.onFun Disjoint fun i => euclideanRectangle (c i) u v) ∧
      (∀ i, euclideanRectangle (c i) u v ⊆ U ∧
        thickening s (frontier (euclideanRectangle (c i) u v)) ⊆ U ∧
        b ≤ μ.real (euclideanRectangle (c i) u v) ∧
        μ.real (thickening s (frontier (euclideanRectangle (c i) u v))) ≤
          ε * μ.real (euclideanRectangle (c i) u v)) ∧
      μ.real U - 2 * μ.real (thickening (s + 2 * Real.sqrt ((max du ds : ℕ) + 1) * u) (frontier U)) -
        (1 + (2 : ℝ) ^ (du + ds) / ε) * (μ.real univ *
          (du * (s / (u - s)) + ds * (s / (v - s)))) -
        (volume.real U / ((2 * u) ^ du * (2 * v) ^ ds)) * b ≤
        ∑ i, μ.real (euclideanRectangle (c i) u v) := by
  obtain ⟨N, c, hDisj, hCell, hMass⟩ := exists_euclideanRectangle_cover μ U hU hBdd hs hsv hvu hε hb
  obtain ⟨K, hK, hMassK⟩ := exists_euclideanRectangle_subfamily_with_collar μ c hU hs
    (hs.trans hsv) hvu (fun i => (hCell i).1) hDisj
  let e : Fin K.card ≃ ↥K := K.equivFin.symm
  let c' : Fin K.card → Coordinates := fun i => c (e i)
  refine ⟨K.card, c', ?_, ?_, ?_⟩
  · intro i j hij
    exact hDisj (fun he => hij (e.injective (Subtype.ext he)))
  · intro i
    exact ⟨(hCell (e i)).1, hK (e i) (e i).2, (hCell (e i)).2⟩
  · have hSum : ∑ i, μ.real (euclideanRectangle (c' i) u v) =
        ∑ i ∈ K, μ.real (euclideanRectangle (c i) u v) := by
      simp only [c']
      rw [e.sum_comp (fun i : K => μ.real (euclideanRectangle (c i) u v)),
        Finset.sum_coe_sort K (fun i => μ.real (euclideanRectangle (c i) u v))]
    have hOld := measureReal_mono (μ := μ) (thickening_mono (le_add_of_nonneg_left hs.le)
      (frontier U) (δ₁ := 2 * Real.sqrt ((max du ds : ℕ) + 1) * u))
    rw [hSum]
    linarith only [hMass, hMassK, hOld]

end RenormalisationCLT.Pesin.Maldonado
