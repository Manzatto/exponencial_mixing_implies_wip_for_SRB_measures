import RenormalisationCLT.CitedProofs.TightnessDyadic
import RenormalisationCLT.CitedProofs.TightnessTimeChange

/-! Billingsley's tightness criterion for an arbitrary continuous
nondecreasing clock and all admissible exponents. -/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal unitInterval

noncomputable section

namespace RenormalisationCLT.CitedProofs

private theorem exists_geometric_increment_ratio {κ θ : ℝ} (hκ : 0 ≤ κ) (hθ : 1 < θ) :
    ∃ q ∈ Ioo (0 : ℝ) 1,
      2 * q ^ (-κ) * (2 : ℝ) ^ (-θ) < 1 := by
  let d := (θ - 1) / (2 * (κ + 1))
  have hd : 0 < d := div_pos (sub_pos.mpr hθ) (by positivity)
  let q := (2 : ℝ) ^ (-d)
  have hq : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
  have hq₁ : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hd)
  refine ⟨q, ⟨hq, hq₁⟩, ?_⟩
  have hNum : 2 * d * (κ + 1) = θ - 1 := by dsimp [d]; field_simp
  have hdκ : 2 * d * κ ≤ θ - 1 := by nlinarith only [hNum, hd]
  have hEx : (1 + (-d) * (-κ) + -θ) < 0 := by nlinarith only [hdκ, hθ]
  have hId : 2 * q ^ (-κ) * (2 : ℝ) ^ (-θ) = (2 : ℝ) ^ (1 + (-d) * (-κ) + -θ) := by
    rw [Real.rpow_add (by norm_num), Real.rpow_add (by norm_num), Real.rpow_one,
      Real.rpow_mul (by norm_num)]
  rw [hId]
  exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hEx

private theorem prob_dyadic_level_le (P : Measure PathSpace) {κ θ L q : ℝ}
    (_hθ : 0 ≤ θ) (hL : 0 < L) (hq : 0 < q)
    (hInc : ∀ s t : I, ∀ ε > (0 : ℝ),
      P {w | ε ≤ |w t - w s|} ≤ ENNReal.ofReal (ε ^ (-κ) * (L * |(t : ℝ) - s|) ^ θ))
    (k : ℕ) :
    P (⋃ i ∈ Finset.range (2 ^ k), {w | q ^ k < |incr k i w|}) ≤
      ENNReal.ofReal (L ^ θ * (2 * q ^ (-κ) * (2 : ℝ) ^ (-θ)) ^ k) := by
  have hBase (i : ℕ) (hi : i < 2 ^ k) :
      P {w | q ^ k < |incr k i w|} ≤ ENNReal.ofReal (L ^ θ * (q ^ (-κ) * (2 : ℝ) ^ (-θ)) ^ k) := by
    have hPow : (0 : ℝ) < 2 ^ k := by positivity
    have hi' : (i + 1 : ℝ) ≤ 2 ^ k := by exact_mod_cast hi
    let s : I := ⟨(i : ℝ) / 2 ^ k, ⟨by positivity, (div_le_one hPow).mpr (by linarith)⟩⟩
    let t : I := ⟨(i + 1 : ℝ) / 2 ^ k, ⟨by positivity, (div_le_one hPow).mpr hi'⟩⟩
    have hSub : {w : PathSpace | q ^ k < |incr k i w|} ⊆ {w | q ^ k ≤ |w t - w s|} := by
      intro w hw
      have hE : incr k i w = w t - w s := by
        change ev w (t : ℝ) - ev w (s : ℝ) = _
        rw [ev_coe, ev_coe]
      change q ^ k ≤ |w t - w s|
      rw [← hE]
      exact hw.le
    refine (measure_mono hSub).trans ((hInc s t _ (pow_pos hq _)).trans (le_of_eq ?_))
    have hDist : (t : ℝ) - s = (2 ^ k)⁻¹ := by
      dsimp [t, s]
      rw [← sub_div]
      ring
    have hScale : ((2 : ℝ) ^ k)⁻¹ ^ θ = ((2 : ℝ) ^ (-θ)) ^ k := by
      rw [Real.inv_rpow (by positivity), ← Real.rpow_pow_comm (by norm_num : (0 : ℝ) ≤ 2),
        ← inv_pow, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    rw [hDist, abs_of_nonneg (by positivity), Real.mul_rpow hL.le (by positivity),
      hScale, ← Real.rpow_pow_comm hq.le, mul_pow]
    congr 1
    ring
  refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum
    fun i hi => hBase i (Finset.mem_range.mp hi)).trans (le_of_eq ?_))
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  push_cast
  rw [← mul_assoc, mul_comm ((2 : ℝ) ^ k), mul_assoc, ← mul_pow]
  congr 2
  ring

private theorem tight_of_linear_increment_bound (P : ℕ → Measure PathSpace) {κ θ L : ℝ}
    (hκ : 0 ≤ κ) (hθ : 1 < θ) (hL : 0 < L)
    (hInit : IsTightMeasureSet (range fun n => (P n).map (fun w => w 0)))
    (hInc : ∀ n, ∀ s t : I, ∀ ε > (0 : ℝ),
      P n {w | ε ≤ |w t - w s|} ≤ ENNReal.ofReal (ε ^ (-κ) * (L * |(t : ℝ) - s|) ^ θ)) :
    IsTightMeasureSet (range P) := by
  obtain ⟨q, hq, hRatio⟩ := exists_geometric_increment_ratio hκ hθ
  let ρ := 2 * q ^ (-κ) * (2 : ℝ) ^ (-θ)
  have hρ : 0 ≤ ρ :=
    mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hq.1.le _))
      (Real.rpow_nonneg (by norm_num) _)
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at hInit ⊢
  intro ε hε
  obtain ⟨δ, _, hδ, hδε⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
  have hδ₀ : 0 < δ := ENNReal.ofReal_pos.mp hδ
  have hHalf : 0 < ENNReal.ofReal (δ / 2) := ENNReal.ofReal_pos.mpr (half_pos hδ₀)
  obtain ⟨J, hJ, hMassJ⟩ := hInit (ENNReal.ofReal (δ / 2)) hHalf
  obtain ⟨R, hR⟩ := hJ.isBounded.subset_closedBall (0 : ℝ)
  have hMassR (n : ℕ) : P n {w | R < |w 0|} ≤ ENNReal.ofReal (δ / 2) := by
    have hJm := hMassJ ((P n).map (fun w => w 0)) ⟨n, rfl⟩
    rw [Measure.map_apply (continuous_eval_const (0 : I)).measurable hJ.isClosed.measurableSet.compl] at hJm
    refine (measure_mono ?_).trans hJm
    intro w hw hwJ
    have hh := Metric.mem_closedBall.mp (hR hwJ)
    rw [Real.dist_eq, sub_zero] at hh
    exact (not_lt_of_ge hh) hw
  have hDecay : Tendsto (fun m : ℕ => (L ^ θ / (1 - ρ)) * ρ ^ m) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ hRatio).const_mul _
  obtain ⟨m₀, hm₀⟩ := (hDecay.eventually_lt_const (half_pos hδ₀)).exists
  let K := dyadicCompactSet R q m₀
  refine ⟨K, isCompact_dyadicCompactSet R q m₀ hq.1.le hq.2, ?_⟩
  rintro _ ⟨n, rfl⟩
  let B (k : ℕ) : Set PathSpace := ⋃ i ∈ Finset.range (2 ^ k), {w | q ^ k < |incr k i w|}
  have hCover : Kᶜ ⊆ {w | R < |w 0|} ∪ ⋃ j : ℕ, B (m₀ + j) := by
    intro w hw
    by_cases h : R < |w 0|
    · exact Or.inl h
    · right
      simp only [K, dyadicCompactSet, mem_compl_iff, mem_ofPred_eq, le_of_not_gt h, true_and,
        not_forall, not_le] at hw
      obtain ⟨k, i, hk, hi, hw⟩ := hw
      refine mem_iUnion.mpr ⟨k - m₀, ?_⟩
      rw [Nat.add_sub_of_le hk]
      exact mem_iUnion₂.mpr ⟨i, Finset.mem_range.mpr hi, hw⟩
  have hS : Summable fun j : ℕ => L ^ θ * ρ ^ (m₀ + j) := by
    simp only [pow_add, ← mul_assoc]
    exact (summable_geometric_of_lt_one hρ hRatio).mul_left _
  have hTail : P n (⋃ j : ℕ, B (m₀ + j)) ≤ ENNReal.ofReal (δ / 2) := by
    refine (measure_iUnion_le _).trans ((tsum_le_tsum
      (fun j => prob_dyadic_level_le _ (zero_le_one.trans hθ.le) hL hq.1 (hInc n) _)).trans ?_)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hS]
    apply ENNReal.ofReal_le_ofReal
    simp only [pow_add, ← mul_assoc, tsum_mul_left, tsum_geometric_of_lt_one hρ hRatio]
    exact (show L ^ θ * ρ ^ m₀ * (1 - ρ)⁻¹ = L ^ θ / (1 - ρ) * ρ ^ m₀ by ring).trans_le hm₀.le
  refine (measure_mono hCover).trans ((measure_union_le _ _).trans
    ((add_le_add (hMassR n) hTail).trans ?_))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
  exact hδε.le

/-- **Theorem 4.4** of the manuscript. It is stated for the path laws and
allows tight initial values, any `κ ≥ 0`, and any continuous nondecreasing
clock in the increment bound. -/
theorem Theorem_4_4 (P : ℕ → Measure PathSpace) (F : I → ℝ) (hF : Continuous F)
    (hFmono : Monotone F) {κ θ : ℝ} (hκ : 0 ≤ κ) (hθ : 1 < θ)
    (hInit : IsTightMeasureSet (range fun n => (P n).map (fun w => w 0)))
    (hInc : ∀ n, ∀ s t : I, ∀ ε > (0 : ℝ),
      P n {w | ε ≤ |w t - w s|} ≤ ENNReal.ofReal (ε ^ (-κ) * |F t - F s| ^ θ)) :
    IsTightMeasureSet (range P) := by
  obtain ⟨e, L, hL, he₀, _, heF⟩ := exists_tightness_timeChange F hF hFmono
  let u (w : PathSpace) := w.comp (⟨e.symm, e.symm.continuous⟩ : C(I, I))
  let v (w : PathSpace) := w.comp (⟨e, e.continuous⟩ : C(I, I))
  have hu : Continuous u := ContinuousMap.continuous_precomp _
  have hv : Continuous v := ContinuousMap.continuous_precomp _
  have hInv₀ : e.symm 0 = 0 := e.injective (by rw [e.apply_symm_apply, he₀])
  let Q (n : ℕ) := (P n).map u
  have hQ₀ (n : ℕ) : (Q n).map (fun w => w 0) = (P n).map (fun w => w 0) := by
    rw [show Q n = (P n).map u from rfl, Measure.map_map (continuous_eval_const 0).measurable hu.measurable]
    congr 1
    funext w
    change w (e.symm 0) = w 0
    rw [hInv₀]
  have hQT : IsTightMeasureSet (range Q) :=
    tight_of_linear_increment_bound Q hκ hθ hL (by simpa only [hQ₀] using hInit) (by
      intro n s t ε hε
      have hC : Continuous (fun w : PathSpace => |w t - w s|) :=
        ((continuous_eval_const t).sub (continuous_eval_const s)).abs
      rw [show Q n = (P n).map u from rfl, Measure.map_apply hu.measurable
        (isClosed_le continuous_const hC).measurableSet]
      have he := heF (e.symm s) (e.symm t)
      rw [e.apply_symm_apply, e.apply_symm_apply] at he
      exact (hInc n (e.symm s) (e.symm t) ε hε).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) he (zero_le_one.trans hθ.le))
          (Real.rpow_nonneg hε.le _))))
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at hQT ⊢
  intro ε hε
  obtain ⟨K, hK, hMass⟩ := hQT ε hε
  have hK' := hK.image hv
  refine ⟨v '' K, hK', ?_⟩
  rintro _ ⟨n, rfl⟩
  have hId : v ∘ u = id := by
    funext w
    ext t
    change w (e.symm (e t)) = w t
    rw [e.symm_apply_apply]
  have hP : (Q n).map v = P n := by
    rw [show Q n = (P n).map u from rfl, Measure.map_map hv.measurable hu.measurable, hId, Measure.map_id]
  rw [← hP, Measure.map_apply hv.measurable hK'.isClosed.measurableSet.compl]
  have hSub : v ⁻¹' (v '' K)ᶜ ⊆ Kᶜ := by
    intro w hw hwt
    exact (show v w ∉ v '' K from hw) (mem_image_of_mem v hwt)
  exact (measure_mono hSub).trans (hMass _ ⟨n, rfl⟩)

end RenormalisationCLT.CitedProofs
