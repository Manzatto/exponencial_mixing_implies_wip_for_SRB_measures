import RenormalisationCLT.Manifold.ThinBoundaries

/-! Measurable selection among finitely many pivots with controlled boundary mass. -/

open Set MeasureTheory
open scoped ENNReal

noncomputable section

namespace RenormalisationCLT.PesinCharts

variable {X : Type*} [MeasurableSpace X] {J : Type*} [Fintype J] [Nonempty J] [LinearOrder J]
  [MeasurableSpace J] [MeasurableSingletonClass J]

/-- Choose a pivot whose score exceeds its threshold. The thresholds can be
selected so that the distance in score to a change of pivot has a linear lower tail. -/
theorem exists_pivot_selection (μ : Measure X) [IsFiniteMeasure μ] (score : J → X → ℝ)
    (hm : ∀ j, Measurable (score j)) {a b : ℝ} (hab : a < b) (hcover : ∀ x, ∃ j, b ≤ score j x) :
    ∃ (r : J → ℝ) (pick : X → J) (w : X → ℝ) (C : ℝ),
      (∀ j, r j ∈ Ioo a b) ∧ Measurable pick ∧ (∀ x, r (pick x) < score (pick x) x) ∧
      Measurable w ∧ 0 ≤ C ∧ (∀ t > 0, μ {x | w x < t} ≤ ENNReal.ofReal (C * t)) ∧
      ∀ x y, (∀ j, |score j y - score j x| < w x) → pick y = pick x := by
  classical
  choose r hr k hk ht using fun j => Manifold.exists_level_thin_bands μ (score j) (hm j) hab
  let available (x : X) := Finset.univ.filter (fun j => r j < score j x)
  have hAvail (x : X) : (available x).Nonempty := by
    obtain ⟨j, hj⟩ := hcover x
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hr j).2.trans_le hj⟩⟩
  let pick (x : X) := (available x).min' (hAvail x)
  have hP (x : X) : r (pick x) < score (pick x) x :=
    (Finset.mem_filter.mp ((available x).min'_mem (hAvail x))).2
  have hPick (x : X) (j : J) : pick x = j ↔ r j < score j x ∧
      ∀ k, k < j → ¬ r k < score k x := by
    change (available x).min' (hAvail x) = j ↔ _
    rw [Finset.min'_eq_iff]
    simp only [available, Finset.mem_filter, Finset.mem_univ, true_and]
    exact and_congr_right fun _ => ⟨fun h i hi hj => not_le_of_gt hi (h i hj),
      fun h i hj => le_of_not_gt fun hi => h i hi hj⟩
  have hMeas : Measurable pick := by
    apply measurable_to_countable'
    intro j
    have hs : pick ⁻¹' {j} = {x | r j < score j x} ∩
        ⋂ k : J, if k < j then {x | r k < score k x}ᶜ else univ := by
      ext x
      simp only [mem_preimage, mem_singleton_iff, hPick, mem_inter_iff, mem_iInter, Set.mem_ofPred_eq]
      apply and_congr_right
      intro _
      constructor
      · intro h k
        by_cases hkj : k < j
        · simpa only [ite_eq_left hkj, mem_compl_iff, Set.mem_ofPred_eq] using h k hkj
        · simp [hkj]
      · intro h k hkj
        simpa only [ite_eq_left hkj, mem_compl_iff, Set.mem_ofPred_eq] using h k
    rw [hs]
    refine (measurableSet_lt measurable_const (hm j)).inter (MeasurableSet.iInter fun k => ?_)
    split_ifs
    · exact (measurableSet_lt measurable_const (hm k)).compl
    · exact MeasurableSet.univ
  let w : X → ℝ := fun x => ⨅ j, |score j x - r j|
  have hw : Measurable w :=
    Measurable.iInf fun j => continuous_abs.measurable.comp ((hm j).sub_const _)
  refine ⟨r, pick, w, ∑ j, k j, hr, hMeas, hP, hw, Finset.sum_nonneg (fun j _ => hk j), ?_, ?_⟩
  · intro t ht'
    have hsub : {x | w x < t} ⊆ ⋃ j, {x | |score j x - r j| < t} := by
      intro x hx
      by_contra h
      rw [mem_iUnion, not_exists] at h
      have hge : t ≤ w x := le_ciInf fun j => le_of_not_gt (h j)
      exact (not_lt_of_ge hge) hx
    calc
      μ {x | w x < t} ≤ μ (⋃ j, {x | |score j x - r j| < t}) := measure_mono hsub
      _ ≤ ∑' j, μ {x | |score j x - r j| < t} := measure_iUnion_le _
      _ ≤ ∑' j, ENNReal.ofReal (k j * t) := tsum_le_tsum fun j => ht j t ht'
      _ = ENNReal.ofReal ((∑ j, k j) * t) := by
        rw [tsum_fintype, Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg (fun j _ => mul_nonneg (hk j) ht'.le)]
  · intro x y hxy
    have hval (j : J) : r j < score j y ↔ r j < score j x := by
      have hgap : w x ≤ |score j x - r j| :=
        ciInf_le ⟨0, fun _ ⟨i, hi⟩ => hi ▸ abs_nonneg _⟩ j
      have hdiff := abs_lt.mp ((hxy j).trans_le hgap)
      constructor
      · intro hy
        by_contra! hx
        rw [abs_of_nonpos (sub_nonpos.mpr hx)] at hdiff
        linarith [hdiff.2]
      · intro hx
        by_contra! hy
        rw [abs_of_nonneg (sub_nonneg.mpr hx.le)] at hdiff
        linarith [hdiff.1]
    have hSet : available y = available x := by
      ext j
      simpa only [available, Finset.mem_filter, Finset.mem_univ, true_and] using hval j
    change (available y).min' (hAvail y) = pick x
    rw [Finset.min'_eq_iff, hSet]
    exact (Finset.min'_eq_iff (available x) (hAvail x) (pick x)).mp rfl

end RenormalisationCLT.PesinCharts
