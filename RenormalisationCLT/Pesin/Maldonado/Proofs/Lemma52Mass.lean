import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The finite mass selections used in the equidistribution estimates. -/

open scoped BigOperators

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado

variable {ι : Type*}

/-- Discarding indices whose local loss exceeds a fraction of their mass
costs at most the total loss divided by that fraction. -/
theorem sum_filter_mass_of_relative_loss (s : Finset ι) (mass loss : ι → ℝ)
    (hloss : ∀ i ∈ s, 0 ≤ loss i) {t : ℝ} (ht : 0 < t) :
    ∃ s' ⊆ s, (∀ i ∈ s', loss i ≤ t * mass i) ∧
      (∑ i ∈ s, mass i) - (∑ i ∈ s, loss i) / t ≤ ∑ i ∈ s', mass i := by
  classical
  let keep (i : ι) := loss i ≤ t * mass i
  let s' := s.filter keep
  let bad := s.filter (fun i => ¬ keep i)
  have hS : (∑ i ∈ s', mass i) + (∑ i ∈ bad, mass i) = ∑ i ∈ s, mass i :=
    Finset.sum_filter_add_sum_filter_not s keep mass
  have hBad : t * (∑ i ∈ bad, mass i) ≤ ∑ i ∈ s, loss i := by
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ i ∈ bad, loss i := Finset.sum_le_sum fun i hi =>
        le_of_lt (lt_of_not_ge (Finset.mem_filter.mp hi).2)
      _ ≤ ∑ i ∈ s, loss i := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun i hi _ => hloss i hi)
  have hBad' : (∑ i ∈ bad, mass i) ≤ (∑ i ∈ s, loss i) / t := by
    apply (le_div_iff₀ ht).mpr
    rwa [mul_comm]
  exact ⟨s', Finset.filter_subset _ _, fun i hi => (Finset.mem_filter.mp hi).2, by linarith⟩

/-- Comparable total mass and nearly constant masses within each family
imply a comparison at each common index. This is the averaging in (5.32). -/
theorem mass_compare_of_sums (s : Finset ι) (a b : ι → ℝ) {A B C : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (ha : ∀ i ∈ s, ∀ j ∈ s, a i ≤ A * a j) (hb : ∀ i ∈ s, ∀ j ∈ s, b i ≤ B * b j)
    (hab : (∑ i ∈ s, a i) ≤ C * ∑ i ∈ s, b i)
    (hba : (∑ i ∈ s, b i) ≤ C * ∑ i ∈ s, a i) :
    ∀ i ∈ s, a i ≤ (A * C * B) * b i ∧ b i ≤ (A * C * B) * a i := by
  have hCompare (x y : ι → ℝ) (L R : ℝ) (hL : 0 ≤ L)
      (hx : ∀ i ∈ s, ∀ j ∈ s, x i ≤ L * x j)
      (hy : ∀ i ∈ s, ∀ j ∈ s, y i ≤ R * y j)
      (hxy : (∑ i ∈ s, x i) ≤ C * ∑ i ∈ s, y i)
      (i : ι) (hi : i ∈ s) : x i ≤ L * C * R * y i := by
    have h1 : (s.card : ℝ) * x i ≤ L * (∑ j ∈ s, x j) := by
      rw [Finset.mul_sum, ← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun j hj => hx i hi j hj
    have h2 : (∑ j ∈ s, y j) ≤ (s.card : ℝ) * (R * y i) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun j hj => hy j hj i hi
    apply le_of_mul_le_mul_left _ (show 0 < (s.card : ℝ) by
      exact_mod_cast Finset.card_pos.mpr ⟨i, hi⟩)
    calc
      _ ≤ L * (∑ j ∈ s, x j) := h1
      _ ≤ L * (C * ∑ j ∈ s, y j) := mul_le_mul_of_nonneg_left hxy hL
      _ ≤ L * (C * ((s.card : ℝ) * (R * y i))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hC) hL
      _ = _ := by ring
  intro i hi
  refine ⟨hCompare a b A B hA ha hb hab i hi, ?_⟩
  convert hCompare b a B A hB hb ha hba i hi using 1
  ring

/-- Once the trimmed cells equidistribute at accuracy `ε²/16`, the original
cells admit the required `1+ε` comparison after discarding small total
reference mass. This implements the final selection (5.33)–(5.35). -/
theorem select_equidistributed_cells (s : Finset ι) (ref trimmed full : ι → ℝ)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (href : ∀ i ∈ s, 0 ≤ ref i) (hle : ∀ i ∈ s, trimmed i ≤ full i)
    (hcl : ∀ i ∈ s, ref i ≤ (1 + ε ^ 2 / 16) * trimmed i)
    (hcu : ∀ i ∈ s, trimmed i ≤ (1 + ε ^ 2 / 16) * ref i)
    (hcover : 1 - ε ^ 2 / 16 < ∑ i ∈ s, ref i)
    (hfull : (∑ i ∈ s, full i) ≤ 1) :
    ∃ s' ⊆ s, 1 - ε < (∑ i ∈ s', ref i) ∧
      ∀ i ∈ s', ref i ≤ (1 + ε) * full i ∧ full i ≤ (1 + ε) * ref i := by
  let η := ε ^ 2 / 16
  have hcover' : 1 - η < ∑ i ∈ s, ref i := hcover
  let loss (i : ι) := full i - trimmed i
  have hloss : ∀ i ∈ s, 0 ≤ loss i := fun i hi => sub_nonneg.mpr (hle i hi)
  have hη : 0 ≤ η := by dsimp [η]; positivity
  have hηε : η ≤ ε / 16 := by
    dsimp [η]
    nlinarith [mul_nonneg hε.le (sub_nonneg.mpr hε1)]
  have hTrimPos (i : ι) (hi : i ∈ s) : 0 ≤ trimmed i :=
    nonneg_of_mul_nonneg_right ((href i hi).trans (hcl i hi)) (by positivity : 0 < 1 + η)
  have hTrimMass : 1 - 2 * η ≤ ∑ i ∈ s, trimmed i := by
    have hs : (∑ i ∈ s, ref i) ≤ (1 + η) * (∑ i ∈ s, trimmed i) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i hi => hcl i hi
    by_contra! h
    have h' := mul_lt_mul_of_pos_left h (show 0 < 1 + η by positivity)
    nlinarith [hcover'.trans_le hs, sq_nonneg η]
  have hLossMass : (∑ i ∈ s, loss i) ≤ 2 * η := by
    dsimp [loss]
    rw [Finset.sum_sub_distrib]
    linarith
  obtain ⟨s', hSub, hKeep, hKeepMass⟩ :=
    sum_filter_mass_of_relative_loss s ref loss hloss (half_pos hε)
  have hHalf : (∑ i ∈ s, loss i) / (ε / 2) ≤ ε / 4 := by
    apply (div_le_iff₀ (half_pos hε)).mpr
    exact hLossMass.trans_eq (by dsimp [η]; ring)
  refine ⟨s', hSub, by linarith [hcover'], ?_⟩
  intro i hi
  have his := hSub hi
  constructor
  · exact (hcl i his).trans
      (mul_le_mul (show 1 + η ≤ 1 + ε by linarith) (hle i his) (hTrimPos i his) (by positivity))
  · calc
      _ = trimmed i + loss i := by dsimp [loss]; ring
      _ ≤ (1 + η) * ref i + (ε / 2) * ref i := add_le_add (hcu i his) (hKeep i hi)
      _ = (1 + η + ε / 2) * ref i := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (href i his)

open Set MeasureTheory
open scoped ENNReal

/-- Normalize a good pullback component using the mass of the good
source plaques. The four multiplicative comparisons account for (5.6)–(5.10)
of Lemma 5.1. The statement is numerical and fixes the conditional index. -/
theorem compare_good_pullback_mass
    {source cover target inter good conditional A B C D : ℝ}
    (hSource : 0 < source) (hCover : 0 < cover)
    (hTarget : 0 ≤ target) (hCond : 0 ≤ conditional)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hMix₁ : inter ≤ A * (source * target))
    (hMix₂ : source * target ≤ A * inter)
    (hGood₁ : good ≤ B * inter) (hGood₂ : inter ≤ B * good)
    (hCover₁ : cover ≤ C * source) (hCover₂ : source ≤ C * cover)
    (hCond₁ : conditional ≤ D * (good / cover)) (hCond₂ : good / cover ≤ D * conditional) :
    conditional ≤ (A * B * C * D) * target ∧ target ≤ (A * B * C * D) * conditional := by
  have hG₁ : good ≤ (A * B) * (source * target) := by
    calc
      good ≤ B * inter := hGood₁
      _ ≤ B * (A * (source * target)) := mul_le_mul_of_nonneg_left hMix₁ hB
      _ = _ := by ring
  have hG₂ : source * target ≤ (A * B) * good := by
    calc
      source * target ≤ A * inter := hMix₂
      _ ≤ A * (B * good) := mul_le_mul_of_nonneg_left hGood₂ hA
      _ = _ := by ring
  have hAB : 0 ≤ A * B := mul_nonneg hA hB
  constructor
  · have hNorm : good / cover ≤ (A * B * C) * target := by
      apply (div_le_iff₀ hCover).2
      calc
        good ≤ (A * B) * (source * target) := hG₁
        _ ≤ (A * B) * ((C * cover) * target) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hCover₂ hTarget) hAB
        _ = _ := by ring
    exact (hCond₁.trans (mul_le_mul_of_nonneg_left hNorm hD)).trans_eq (by ring)
  · apply le_of_mul_le_mul_left _ hSource
    calc
      _ = source * target := rfl
      _ ≤ (A * B) * good := hG₂
      _ ≤ (A * B) * ((D * conditional) * cover) :=
        mul_le_mul_of_nonneg_left ((div_le_iff₀ hCover).mp hCond₂) hAB
      _ ≤ (A * B) * ((D * conditional) * (C * source)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hCover₁ (mul_nonneg hD hCond)) hAB
      _ = _ := by ring

/-- For one conditional measure, convert the trimmed mass estimates (5.32)
and the reference covering estimate (5.27) into (B1) for the full sets.
The family of targets is fixed before making this selection. -/
theorem select_equidistributed_sets_of_trimmed
    {X : Type*} [MeasurableSpace X] (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (s : Finset ι)
    (B A A₀ : ι → Set X) {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hBd : (s : Set ι).PairwiseDisjoint B) (hAd : (s : Set ι).PairwiseDisjoint A)
    (hB : ∀ i ∈ s, MeasurableSet (B i)) (hA : ∀ i ∈ s, MeasurableSet (A i))
    (hsub : ∀ i ∈ s, A₀ i ⊆ A i)
    (hl : ∀ i ∈ s, μ (B i) ≤ ENNReal.ofReal (1 + ε ^ 2 / 16) * ν (A₀ i))
    (hu : ∀ i ∈ s, ν (A₀ i) ≤ ENNReal.ofReal (1 + ε ^ 2 / 16) * μ (B i))
    (hcover : ENNReal.ofReal (1 - ε ^ 2 / 16) < μ (⋃ i ∈ s, B i)) :
    ∃ s' ⊆ s, ENNReal.ofReal (1 - ε) < μ (⋃ i ∈ s', B i) ∧
      ∀ i ∈ s', μ (B i) ≤ ENNReal.ofReal (1 + ε) * ν (A i) ∧
        ν (A i) ≤ ENNReal.ofReal (1 + ε) * μ (B i) := by
  have hr (i : ι) : 0 ≤ μ.real (B i) := ENNReal.toReal_nonneg
  have hle (i : ι) (hi : i ∈ s) : ν.real (A₀ i) ≤ ν.real (A i) :=
    measureReal_mono (hsub i hi)
  have hlR (i : ι) (hi : i ∈ s) : μ.real (B i) ≤ (1 + ε ^ 2 / 16) * ν.real (A₀ i) := by
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
      (hl i hi)
    simpa only [measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity :
      0 ≤ 1 + ε ^ 2 / 16)] using h
  have huR (i : ι) (hi : i ∈ s) : ν.real (A₀ i) ≤ (1 + ε ^ 2 / 16) * μ.real (B i) := by
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
      (hu i hi)
    simpa only [measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity :
      0 ≤ 1 + ε ^ 2 / 16)] using h
  have hcov : 1 - ε ^ 2 / 16 < ∑ i ∈ s, μ.real (B i) := by
    rw [← measureReal_biUnion_finset hBd hB]
    apply (ENNReal.ofReal_lt_iff_lt_toReal _ (measure_ne_top μ _)).mp hcover
    nlinarith [mul_nonneg hε.le (sub_nonneg.mpr hε₁)]
  have hsum : (∑ i ∈ s, ν.real (A i)) ≤ 1 := by
    rw [← measureReal_biUnion_finset hAd hA, ← probReal_univ (μ := ν)]
    exact measureReal_mono (subset_univ _)
  obtain ⟨s', hs', hs'cov, hcmp⟩ :=
    select_equidistributed_cells s (fun i => μ.real (B i)) (fun i => ν.real (A₀ i))
      (fun i => ν.real (A i)) hε hε₁ (fun i _ => hr i) hle hlR huR hcov hsum
  refine ⟨s', hs', ?_, fun i hi => ?_⟩
  · have hd' : (s' : Set ι).PairwiseDisjoint B := by
      intro i hi j hj hij
      exact hBd (hs' hi) (hs' hj) hij
    have hB' : ∀ i ∈ s', MeasurableSet (B i) := fun i hi => hB i (hs' hi)
    rw [← measureReal_biUnion_finset hd' hB'] at hs'cov
    exact (ENNReal.ofReal_lt_iff_lt_toReal (sub_nonneg.mpr hε₁) (measure_ne_top μ _)).2 hs'cov
  · obtain ⟨h₁, h₂⟩ := hcmp i hi
    constructor
    · rw [← ofReal_measureReal (measure_ne_top μ (B i)), ← ofReal_measureReal (measure_ne_top ν (A i)),
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ 1 + ε)]
      exact ENNReal.ofReal_le_ofReal h₁
    · rw [← ofReal_measureReal (measure_ne_top ν (A i)), ← ofReal_measureReal (measure_ne_top μ (B i)),
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ 1 + ε)]
      exact ENNReal.ofReal_le_ofReal h₂

/-- From a covering estimate for the good source components in one plaque,
deduce the target covering and the full conditional comparisons in (E1).
The comparison of the trimmed masses is supplied by (P8) and mixing. -/
theorem select_lemma51_boxes_of_conditional_cover
    {X : Type*} [MeasurableSpace X] (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (s : Finset ι)
    (B A A₀ : ι → Set X) {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hBd : (s : Set ι).PairwiseDisjoint B) (hAd : (s : Set ι).PairwiseDisjoint A)
    (hB : ∀ i ∈ s, MeasurableSet (B i)) (hA : ∀ i ∈ s, MeasurableSet (A i))
    (hA₀ : ∀ i ∈ s, MeasurableSet (A₀ i)) (hsub : ∀ i ∈ s, A₀ i ⊆ A i)
    (hl : ∀ i ∈ s, μ (B i) ≤ ENNReal.ofReal (1 + ε ^ 2 / 32) * ν (A₀ i))
    (hu : ∀ i ∈ s, ν (A₀ i) ≤ ENNReal.ofReal (1 + ε ^ 2 / 32) * μ (B i))
    (hcover : ENNReal.ofReal (1 - ε ^ 2 / 32) < ν (⋃ i ∈ s, A₀ i)) :
    ∃ s' ⊆ s, ENNReal.ofReal (1 - ε) < μ (⋃ i ∈ s', B i) ∧
      ∀ i ∈ s', μ (B i) ≤ ENNReal.ofReal (1 + ε) * ν (A i) ∧
        ν (A i) ≤ ENNReal.ofReal (1 + ε) * μ (B i) := by
  let η := ε ^ 2 / 32
  have hη : 0 ≤ η := by dsimp [η]; positivity
  have hη₁ : η ≤ 1 := by
    dsimp [η]
    nlinarith [mul_nonneg hε.le (sub_nonneg.mpr hε₁)]
  have hAd₀ : (s : Set ι).PairwiseDisjoint A₀ := by
    intro i hi j hj hij
    exact (hAd hi hj hij).mono (hsub i hi) (hsub j hj)
  have hc₀ : 1 - η < ∑ i ∈ s, ν.real (A₀ i) := by
    rw [← measureReal_biUnion_finset hAd₀ hA₀]
    exact (ENNReal.ofReal_lt_iff_lt_toReal (sub_nonneg.mpr hη₁) (measure_ne_top ν _)).1 hcover
  have hSum : (∑ i ∈ s, ν.real (A₀ i)) ≤ (1 + η) * ∑ i ∈ s, μ.real (B i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have hUpper : ν (A₀ i) ≤ ENNReal.ofReal (1 + η) * μ (B i) := hu i hi
    simpa only [measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity :
      0 ≤ 1 + η)] using ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ _)) hUpper
  have hTargetMass : 1 - 2 * η < ∑ i ∈ s, μ.real (B i) := by
    by_contra! h
    have ht := (hc₀.trans_le hSum).trans_le
      (mul_le_mul_of_nonneg_left h (show 0 ≤ 1 + η by positivity))
    nlinarith [sq_nonneg η]
  have hFactor : ENNReal.ofReal (1 + η) ≤ ENNReal.ofReal (1 + ε ^ 2 / 16) :=
    ENNReal.ofReal_le_ofReal (by dsimp [η]; nlinarith)
  have hFinalCover : ENNReal.ofReal (1 - ε ^ 2 / 16) < μ (⋃ i ∈ s, B i) := by
    have h0 : 0 ≤ 1 - ε ^ 2 / 16 := by
      nlinarith [mul_nonneg hε.le (sub_nonneg.mpr hε₁)]
    apply (ENNReal.ofReal_lt_iff_lt_toReal h0 (measure_ne_top μ _)).2
    rw [← measureReal_def, measureReal_biUnion_finset hBd hB]
    simpa only [show 2 * η = ε ^ 2 / 16 by dsimp [η]; ring] using hTargetMass
  exact select_equidistributed_sets_of_trimmed μ ν s B A A₀ hε hε₁ hBd hAd hB hA hsub
    (fun i hi => (hl i hi).trans (mul_le_mul_of_nonneg_right hFactor bot_le))
    (fun i hi => (hu i hi).trans (mul_le_mul_of_nonneg_right hFactor bot_le)) hFinalCover

end RenormalisationCLT.Pesin.Maldonado
