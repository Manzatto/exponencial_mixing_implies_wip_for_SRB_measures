import RenormalisationCLT.CitedProofs.Maximal

/-! Billingsley's maximal inequality for arbitrary nonnegative weights. -/

open MeasureTheory Set
open scoped ENNReal

namespace RenormalisationCLT.CitedProofs

private theorem exists_interval_weight_split (u : ℕ → ℝ) (hu : ∀ i, 0 ≤ u i)
    {i j : ℕ} (hij : i < j) :
    ∃ k ∈ Finset.Ico i j,
      (∑ l ∈ Finset.Ico i k, u l) ≤ (∑ l ∈ Finset.Ico i j, u l) / 2 ∧
      (∑ l ∈ Finset.Ico (k + 1) j, u l) ≤ (∑ l ∈ Finset.Ico i j, u l) / 2 := by
  classical
  let m := ∑ l ∈ Finset.Ico i j, u l
  have hm : 0 ≤ m := Finset.sum_nonneg fun l _ => hu l
  have h₀ : ∃ k, i ≤ k ∧ k < j ∧ m / 2 ≤ ∑ l ∈ Finset.Ico i (k + 1), u l := by
    refine ⟨j - 1, by omega, by omega, ?_⟩
    rw [show j - 1 + 1 = j by omega]
    exact half_le_self hm
  let k := Nat.find h₀
  have hk : i ≤ k ∧ k < j ∧ m / 2 ≤ ∑ l ∈ Finset.Ico i (k + 1), u l := Nat.find_spec h₀
  refine ⟨k, Finset.mem_Ico.mpr ⟨hk.1, hk.2.1⟩, ?_, ?_⟩
  · by_cases hki : k = i
    · simpa [hki, m] using div_nonneg hm (by norm_num : (0 : ℝ) ≤ 2)
    by_contra! hh
    have hbad : i ≤ k - 1 ∧ k - 1 < j ∧
        m / 2 ≤ ∑ l ∈ Finset.Ico i (k - 1 + 1), u l := by
      refine ⟨by omega, by omega, ?_⟩
      rw [show k - 1 + 1 = k by omega]
      exact hh.le
    have := Nat.find_min' h₀ hbad
    omega
  · have hsum : (∑ l ∈ Finset.Ico i (k + 1), u l) +
        (∑ l ∈ Finset.Ico (k + 1) j, u l) = m :=
      Finset.sum_Ico_consecutive u (by omega) (by omega)
    linarith only [hsum, hk.2.2]

/-- The interval form of the maximal inequality. The right subinterval
starts after the weight that crosses the median. The increment to that
starting point is bounded directly, even for a large median weight. -/
private theorem weighted_maximal_interval {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (n : ℕ) (F : ℕ → Ω → ℝ) (u : ℕ → ℝ) (hu : ∀ i, 0 ≤ u i)
    (hinc : ∀ t : ℝ, 0 < t → ∀ i j : ℕ, i ≤ j → j ≤ n →
      P {ω | t ≤ |F j ω - F i ω|} ≤
        ENNReal.ofReal ((∑ l ∈ Finset.Ico i j, u l) ^ 2 / t ^ 4)) :
    ∀ i j, i ≤ j → j ≤ n → ∀ t > (0 : ℝ),
      P {ω | ∃ k ∈ Finset.Icc i j, t ≤ |F k ω - F i ω|} ≤
        ENNReal.ofReal (60000 * (∑ l ∈ Finset.Ico i j, u l) ^ 2 / t ^ 4) := by
  suffices h : ∀ N i j, j - i = N → i ≤ j → j ≤ n → ∀ t > (0 : ℝ),
      P {ω | ∃ k ∈ Finset.Icc i j, t ≤ |F k ω - F i ω|} ≤
        ENNReal.ofReal (60000 * (∑ l ∈ Finset.Ico i j, u l) ^ 2 / t ^ 4) from
    fun i j hij hj t ht => h (j - i) i j rfl hij hj t ht
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro i j hN hij hj t ht
    rcases hij.eq_or_lt with rfl | hij
    · have he : {ω | ∃ k ∈ Finset.Icc i i, t ≤ |F k ω - F i ω|} = ∅ := by
        ext ω
        simp [ht.not_ge]
      rw [he, measure_empty]
      exact zero_le
    obtain ⟨k, hk, hkl, hkr⟩ := exists_interval_weight_split u hu hij
    obtain ⟨hik, hkj⟩ := Finset.mem_Ico.mp hk
    let m := ∑ l ∈ Finset.Ico i j, u l
    let l := ∑ l ∈ Finset.Ico i k, u l
    let r := ∑ l ∈ Finset.Ico (k + 1) j, u l
    let q := ∑ l ∈ Finset.Ico i (k + 1), u l
    let L := {ω | ∃ v ∈ Finset.Icc i k, t ≤ |F v ω - F i ω|}
    let R := {ω | ∃ v ∈ Finset.Icc (k + 1) j, (9 * t / 10) ≤ |F v ω - F (k + 1) ω|}
    let D := {ω | t / 10 ≤ |F (k + 1) ω - F i ω|}
    have hCover : {ω | ∃ v ∈ Finset.Icc i j, t ≤ |F v ω - F i ω|} ⊆ (L ∪ R) ∪ D := by
      rintro ω ⟨v, hv, hHit⟩
      obtain ⟨hiv, hvj⟩ := Finset.mem_Icc.mp hv
      by_cases hvk : v ≤ k
      · exact Or.inl (Or.inl ⟨v, Finset.mem_Icc.mpr ⟨hiv, hvk⟩, hHit⟩)
      · by_cases hD : ω ∈ D
        · exact Or.inr hD
        · refine Or.inl (Or.inr ⟨v, Finset.mem_Icc.mpr ⟨by omega, hvj⟩, ?_⟩)
          have hT : |F v ω - F i ω| ≤ |F v ω - F (k + 1) ω| + |F (k + 1) ω - F i ω| := by
            simpa only [sub_add_sub_cancel] using
              (abs_add_le (F v ω - F (k + 1) ω) (F (k + 1) ω - F i ω))
          exact le_of_lt (by
            change ¬ t / 10 ≤ |F (k + 1) ω - F i ω| at hD
            linarith only [hHit, hT, lt_of_not_ge hD])
    have hL : P L ≤ ENNReal.ofReal (60000 * l ^ 2 / t ^ 4) :=
      ih (k - i) (by omega) i k rfl hik (by omega) t ht
    have hR : P R ≤ ENNReal.ofReal (60000 * r ^ 2 / (9 * t / 10) ^ 4) :=
      ih (j - (k + 1)) (by omega) (k + 1) j rfl (by omega) hj _ (by positivity)
    have hD : P D ≤ ENNReal.ofReal (q ^ 2 / (t / 10) ^ 4) :=
      hinc _ (by positivity) i (k + 1) (by omega) (by omega)
    have hq : q ≤ m := Finset.sum_le_sum_of_subset_of_nonneg
      (fun s hs => Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hs).1,
        (Finset.mem_Ico.mp hs).2.trans_le (by omega)⟩) (fun s _ _ => hu s)
    have hL₀ : 0 ≤ l := Finset.sum_nonneg fun s _ => hu s
    have hR₀ : 0 ≤ r := Finset.sum_nonneg fun s _ => hu s
    have hq₀ : 0 ≤ q := Finset.sum_nonneg fun s _ => hu s
    have hm : 0 ≤ m := hq₀.trans hq
    calc
      _ ≤ P L + P R + P D := (measure_mono hCover).trans
        ((measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _))
      _ ≤ ENNReal.ofReal (60000 * l ^ 2 / t ^ 4) +
            ENNReal.ofReal (60000 * r ^ 2 / (9 * t / 10) ^ 4) +
            ENNReal.ofReal (q ^ 2 / (t / 10) ^ 4) := add_le_add (add_le_add hL hR) hD
      _ = ENNReal.ofReal (60000 * l ^ 2 / t ^ 4 + 60000 * r ^ 2 / (9 * t / 10) ^ 4 +
            q ^ 2 / (t / 10) ^ 4) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity)]
      _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        change _ ≤ 60000 * m ^ 2 / t ^ 4
        calc
          _ ≤ 60000 * (m / 2) ^ 2 / t ^ 4 + 60000 * (m / 2) ^ 2 / (9 * t / 10) ^ 4 +
              m ^ 2 / (t / 10) ^ 4 := by gcongr
          _ = (60000 / 4 + 60000 / 4 / (9 / 10 : ℝ) ^ 4 + 10000) * m ^ 2 / t ^ 4 := by
            field_simp
            ring
          _ ≤ _ := by gcongr; norm_num

/-- **Theorem 3.1** of the manuscript, with arbitrary nonnegative weights. -/
theorem Theorem_3_1.{u} : ∃ K₀ : ℝ, 0 ≤ K₀ ∧
    ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) (n : ℕ)
      (ξ : ℕ → Ω → ℝ) (u : ℕ → ℝ), (∀ l, 0 ≤ u l) →
      (∀ t : ℝ, 0 < t → ∀ i j : ℕ, i ≤ j → j ≤ n →
        P {ω | t ≤ |∑ l ∈ Finset.Ico i j, ξ l ω|} ≤
          ENNReal.ofReal ((∑ l ∈ Finset.Ico i j, u l) ^ 2 / t ^ 4)) →
      ∀ t : ℝ, 0 < t →
        P {ω | t ≤ (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
            (fun k => |∑ l ∈ Finset.range k, ξ l ω|)} ≤
          ENNReal.ofReal (K₀ * (∑ l ∈ Finset.range n, u l) ^ 2 / t ^ 4) := by
  refine ⟨60000, by norm_num, ?_⟩
  intro Ω _ P n ξ u hu hinc t ht
  let F (k : ℕ) (ω : Ω) := ∑ l ∈ Finset.range k, ξ l ω
  have hF : F 0 = 0 := by ext ω; simp [F]
  have hI (t : ℝ) (ht : 0 < t) (i j : ℕ) (hij : i ≤ j) (hj : j ≤ n) :
      P {ω | t ≤ |F j ω - F i ω|} ≤
        ENNReal.ofReal ((∑ l ∈ Finset.Ico i j, u l) ^ 2 / t ^ 4) := by
    simpa only [Finset.sum_Ico_eq_sub _ hij, F] using hinc t ht i j hij hj
  have hSet : {ω | t ≤ (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
      (fun k => |F k ω|)} = {ω | ∃ k ∈ Finset.Icc 0 n, t ≤ |F k ω - F 0 ω|} := by
    ext ω
    simp only [mem_ofPred_eq, Finset.le_sup'_iff, hF, Pi.zero_apply, sub_zero,
      Finset.mem_range, Finset.mem_Icc, Nat.lt_succ_iff, zero_le, true_and]
  change P {ω | t ≤ (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
    (fun k => |F k ω|)} ≤ _
  rw [hSet]
  simpa only [← Finset.range_eq_Ico] using weighted_maximal_interval P n F u hu hI 0 n (by omega) le_rfl t ht

end RenormalisationCLT.CitedProofs
