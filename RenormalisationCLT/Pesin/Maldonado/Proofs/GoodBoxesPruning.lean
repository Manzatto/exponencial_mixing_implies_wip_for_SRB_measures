import Mathlib.MeasureTheory.Measure.Real

/-! Mass estimates for removing boxes in the good-box construction. -/

namespace RenormalisationCLT.Pesin.Maldonado

open Set MeasureTheory

variable {X ι : Type*} [MeasurableSpace X]

/-- Removing cells whose exceptional fraction exceeds `ε` costs at most
the summed mass of the exceptional sets divided by `ε`. The exceptional
sets may overlap, as for full boundary layers of neighboring cells. -/
theorem exists_cells_small_fraction_of_sum_le (μ : Measure X)
    (s : Finset ι) (C B : ι → Set X) {m ε : ℝ} (hε : 0 < ε)
    (hTotal : (∑ i ∈ s, μ.real (B i)) ≤ m) :
    ∃ t ⊆ s, (∀ i ∈ t, μ.real (B i) ≤ ε * μ.real (C i)) ∧
      (∑ i ∈ s, μ.real (C i)) - m / ε ≤ ∑ i ∈ t, μ.real (C i) := by
  classical
  let keep (i : ι) := μ.real (B i) ≤ ε * μ.real (C i)
  let t := s.filter keep
  let bad := s.filter fun i => ¬ keep i
  have hbBound : (∑ i ∈ bad, μ.real (B i)) ≤ m :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun i _ _ => measureReal_nonneg (μ := μ) (s := B i))).trans hTotal
  have hBad : (∑ i ∈ bad, μ.real (C i)) ≤ m / ε := by
    apply (le_div_iff₀ hε).mpr
    rw [Finset.sum_mul]
    refine (Finset.sum_le_sum fun i hi => ?_).trans hbBound
    have h := not_le.mp (Finset.mem_filter.mp hi).2
    simpa only [mul_comm (μ.real (C i)) ε] using h.le
  have hSplit : (∑ i ∈ t, μ.real (C i)) + (∑ i ∈ bad, μ.real (C i)) =
      ∑ i ∈ s, μ.real (C i) :=
    Finset.sum_filter_add_sum_filter_not s keep _
  refine ⟨t, Finset.filter_subset _ _, fun i hi => (Finset.mem_filter.mp hi).2, ?_⟩
  linarith only [hSplit, hBad]

/-- When each exceptional set is inside a disjoint cell, a measure bound on
their union suffices. In particular this applies to the exceptional set in (P5). -/
theorem exists_cells_small_exceptional_fraction (μ : Measure X) [IsFiniteMeasure μ]
    (s : Finset ι) (C B : ι → Set X) (H : Set X)
    (hDisj : (s : Set ι).PairwiseDisjoint C)
    (hMeas : ∀ i ∈ s, MeasurableSet (B i))
    (hSub : ∀ i ∈ s, B i ⊆ C i)
    (hTotal : (⋃ i ∈ s, B i) ⊆ H) {ε : ℝ} (hε : 0 < ε) :
    ∃ t ⊆ s, (∀ i ∈ t, μ.real (B i) ≤ ε * μ.real (C i)) ∧
      (∑ i ∈ s, μ.real (C i)) - μ.real H / ε ≤ ∑ i ∈ t, μ.real (C i) := by
  have hB : (s : Set ι).PairwiseDisjoint B := by
    intro i hi j hj hij
    exact Disjoint.mono (hSub i hi) (hSub j hj) (hDisj hi hj hij)
  apply exists_cells_small_fraction_of_sum_le μ s C B hε
  rw [← measureReal_biUnion_finset hB hMeas]
  exact measureReal_mono hTotal

/-- In a finite family of cells, removing cells of mass less than `b`
costs at most `s.card * b`. -/
theorem exists_cells_mass_ge (μ : Measure X) (s : Finset ι) (C : ι → Set X)
    {b : ℝ} (hb : 0 ≤ b) :
    ∃ t ⊆ s, (∀ i ∈ t, b ≤ μ.real (C i)) ∧
      (∑ i ∈ s, μ.real (C i)) - s.card * b ≤ ∑ i ∈ t, μ.real (C i) := by
  classical
  let keep (i : ι) := b ≤ μ.real (C i)
  let t := s.filter keep
  let bad := s.filter fun i => ¬ keep i
  have hCard : bad.card ≤ s.card := Finset.card_le_card (Finset.filter_subset _ _)
  have hBad : (∑ i ∈ bad, μ.real (C i)) ≤ s.card * b := by
    calc
      _ ≤ ∑ _i ∈ bad, b := Finset.sum_le_sum fun i hi =>
        (lt_of_not_ge (Finset.mem_filter.mp hi).2).le
      _ = bad.card * b := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ s.card * b := mul_le_mul_of_nonneg_right (by exact_mod_cast hCard) hb
  have hSplit : (∑ i ∈ t, μ.real (C i)) + (∑ i ∈ bad, μ.real (C i)) =
      ∑ i ∈ s, μ.real (C i) :=
    Finset.sum_filter_add_sum_filter_not s keep _
  refine ⟨t, Finset.filter_subset _ _, fun i hi => (Finset.mem_filter.mp hi).2, ?_⟩
  linarith only [hSplit, hBad]

/-- If all cells have the same positive reference volume, their cardinality
is at most the ambient volume divided by the cell volume. -/
theorem card_cells_le_of_reference_volume (ν : Measure X) [IsFiniteMeasure ν]
    (s : Finset ι) (C : ι → Set X) (D : Set X)
    (hDisj : (s : Set ι).PairwiseDisjoint C) (hMeas : ∀ i ∈ s, MeasurableSet (C i))
    (hSub : (⋃ i ∈ s, C i) ⊆ D) {v : ℝ} (hv : 0 < v)
    (hVol : ∀ i ∈ s, ν.real (C i) = v) :
    (s.card : ℝ) ≤ ν.real D / v := by
  apply (le_div_iff₀ hv).mpr
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  calc
    _ = ∑ i ∈ s, ν.real (C i) := Finset.sum_congr rfl fun i hi => (hVol i hi).symm
    _ = ν.real (⋃ i ∈ s, C i) := (measureReal_biUnion_finset hDisj hMeas).symm
    _ ≤ ν.real D := measureReal_mono hSub

/-- Combined pruning estimate for a sum of exceptional masses and a
minimum mass for each cell. -/
theorem exists_cells_pruned_of_sum_le (μ : Measure X)
    (s : Finset ι) (C B : ι → Set X) {m ε b : ℝ} (hε : 0 < ε) (hb : 0 ≤ b)
    (hTotal : (∑ i ∈ s, μ.real (B i)) ≤ m) :
    ∃ t ⊆ s, (∀ i ∈ t, μ.real (B i) ≤ ε * μ.real (C i) ∧ b ≤ μ.real (C i)) ∧
      (∑ i ∈ s, μ.real (C i)) - m / ε - s.card * b ≤ ∑ i ∈ t, μ.real (C i) := by
  obtain ⟨u, hu, hFraction, hMass₁⟩ :=
    exists_cells_small_fraction_of_sum_le μ s C B hε hTotal
  obtain ⟨t, ht, hHeavy, hMass₂⟩ := exists_cells_mass_ge μ u C hb
  have hCard : (u.card : ℝ) ≤ s.card := by exact_mod_cast Finset.card_le_card hu
  have hCost := mul_le_mul_of_nonneg_right hCard hb
  refine ⟨t, ht.trans hu, fun i hi => ⟨hFraction i (ht hi), hHeavy i hi⟩, ?_⟩
  linarith only [hMass₁, hMass₂, hCost]

end RenormalisationCLT.Pesin.Maldonado
