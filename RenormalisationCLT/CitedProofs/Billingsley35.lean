import Mathlib

/-!
# Billingsley, Theorems 3.4 and 3.5 (moments under weak convergence)

* `Billingsley_Theorem_3_4_proof`: Fatou-type lower semicontinuity of `∫ |x|^p` under weak
  convergence (via the portmanteau lemma for lintegrals of nonnegative continuous functions).
* `Billingsley_Theorem_3_5_proof`: a uniform bound on fourth moments gives convergence of the
  first and second moments (truncation + `ε/3` argument).
-/

namespace RenormalisationCLT.CitedProofs

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction

theorem Billingsley_Theorem_3_4_proof {ν : ℕ → ProbabilityMeasure ℝ} {ν' : ProbabilityMeasure ℝ}
    (h : Tendsto ν atTop (𝓝 ν')) (p : ℝ) (hp : 0 < p) :
    ∫⁻ x, ENNReal.ofReal (|x| ^ p) ∂(ν' : Measure ℝ) ≤
      liminf (fun n => ∫⁻ x, ENNReal.ofReal (|x| ^ p) ∂(ν n : Measure ℝ)) atTop := by
  have hcont : Continuous (fun x : ℝ => |x| ^ p) :=
    continuous_abs.rpow_const (fun _ => Or.inr hp.le)
  exact lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure hcont
    (fun x => Real.rpow_nonneg (abs_nonneg x) p)
    (fun G hG => ProbabilityMeasure.le_liminf_measure_open_of_tendsto h hG)

/-- Tail estimate: if `|g - h| ≤ x⁴/K` pointwise then `|∫ g - ∫ h| ≤ (∫ x⁴)/K`. -/
private lemma tail_bound (μ : Measure ℝ) (g h : ℝ → ℝ) (K : ℝ)
    (hgi : Integrable g μ) (hhi : Integrable h μ) (h4 : Integrable (fun x : ℝ => x ^ 4) μ)
    (hb : ∀ x, |g x - h x| ≤ x ^ 4 / K) :
    |∫ x, g x ∂μ - ∫ x, h x ∂μ| ≤ (∫ x, x ^ 4 ∂μ) / K := by
  rw [← integral_sub hgi hhi, ← integral_div]
  calc |∫ x, (g x - h x) ∂μ| ≤ ∫ x, |g x - h x| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ x, x ^ 4 / K ∂μ := integral_mono (hgi.sub hhi).abs (h4.div_const K) hb

/-- Generic truncation argument. -/
private lemma tendsto_integral_of_moment4 {ν : ℕ → ProbabilityMeasure ℝ}
    {ν' : ProbabilityMeasure ℝ} (h : Tendsto ν atTop (𝓝 ν')) (C : ℝ)
    (hint : ∀ n, Integrable (fun x : ℝ => x ^ 4) (ν n : Measure ℝ))
    (hC : ∀ n, ∫ x, x ^ 4 ∂(ν n : Measure ℝ) ≤ C)
    (hint' : Integrable (fun x : ℝ => x ^ 4) (ν' : Measure ℝ))
    (hC' : ∫ x, x ^ 4 ∂(ν' : Measure ℝ) ≤ C)
    (g : ℝ → ℝ) (hg : Continuous g)
    (hgi : ∀ μ : Measure ℝ, Integrable (fun x : ℝ => x ^ 4) μ → IsFiniteMeasure μ →
      Integrable g μ)
    (hb : ∀ K : ℝ, 1 ≤ K → ∀ x, |g x - g (max (-K) (min K x))| ≤ x ^ 4 / K) :
    Tendsto (fun n => ∫ x, g x ∂(ν n : Measure ℝ)) atTop (𝓝 (∫ x, g x ∂(ν' : Measure ℝ))) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set K : ℝ := max 1 (3 * |C| / ε + 1) with hKdef
  have hK1 : 1 ≤ K := le_max_left _ _
  have hK0 : 0 < K := by linarith
  have hCK : C / K < ε / 3 := by
    have h1 : 3 * |C| / ε + 1 ≤ K := le_max_right _ _
    have h2 : 3 * |C| < ε * K := by
      have : 3 * |C| / ε * ε = 3 * |C| := div_mul_cancel₀ _ hε.ne'
      nlinarith
    rw [div_lt_iff₀ hK0]
    have := le_abs_self C
    nlinarith
  have hKK : -K ≤ K := by linarith
  -- the truncated bounded continuous function
  let gc : C(Set.Icc (-K) K, ℝ) := ⟨fun y => g y, hg.comp continuous_subtype_val⟩
  let pc : C(ℝ, Set.Icc (-K) K) := ⟨Set.projIcc (-K) K hKK, continuous_projIcc⟩
  let F : ℝ →ᵇ ℝ := (BoundedContinuousFunction.mkOfCompact gc).compContinuous pc
  have hF : ∀ x, F x = g (max (-K) (min K x)) := fun x => rfl
  have hconv := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h) F
  rw [Metric.tendsto_atTop] at hconv
  obtain ⟨N, hN⟩ := hconv (ε / 3) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have e1 := tail_bound (ν n : Measure ℝ) g F K (hgi _ (hint n) inferInstance)
    (F.integrable _) (hint n) (fun x => by rw [hF]; exact hb K hK1 x)
  have e2 := tail_bound (ν' : Measure ℝ) g F K (hgi _ hint' inferInstance)
    (F.integrable _) hint' (fun x => by rw [hF]; exact hb K hK1 x)
  have e3 := hN n hn
  rw [Real.dist_eq] at e3 ⊢
  have b1 : (∫ x, x ^ 4 ∂(ν n : Measure ℝ)) / K ≤ C / K :=
    div_le_div_of_nonneg_right (hC n) hK0.le
  have b2 : (∫ x, x ^ 4 ∂(ν' : Measure ℝ)) / K ≤ C / K :=
    div_le_div_of_nonneg_right hC' hK0.le
  calc |∫ x, g x ∂(ν n : Measure ℝ) - ∫ x, g x ∂(ν' : Measure ℝ)|
      ≤ |∫ x, g x ∂(ν n : Measure ℝ) - ∫ x, F x ∂(ν n : Measure ℝ)|
        + |∫ x, F x ∂(ν n : Measure ℝ) - ∫ x, F x ∂(ν' : Measure ℝ)|
        + |∫ x, F x ∂(ν' : Measure ℝ) - ∫ x, g x ∂(ν' : Measure ℝ)| := by
        have := abs_sub_le (∫ x, g x ∂(ν n : Measure ℝ)) (∫ x, F x ∂(ν n : Measure ℝ))
          (∫ x, g x ∂(ν' : Measure ℝ))
        have := abs_sub_le (∫ x, F x ∂(ν n : Measure ℝ)) (∫ x, F x ∂(ν' : Measure ℝ))
          (∫ x, g x ∂(ν' : Measure ℝ))
        linarith
    _ < ε / 3 + ε / 3 + ε / 3 := by
        rw [abs_sub_comm (∫ x, F x ∂(ν' : Measure ℝ))]
        linarith
    _ = ε := by ring

private lemma integrable_of_moment4 (μ : Measure ℝ) [IsFiniteMeasure μ] (k : ℕ) (hk : k ≤ 4)
    (h4 : Integrable (fun x : ℝ => x ^ 4) μ) : Integrable (fun x : ℝ => x ^ k) μ := by
  refine Integrable.mono' (h4.add (integrable_const 1))
    (continuous_pow k).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_pow]
  show |x| ^ k ≤ x ^ 4 + 1
  have h4x : |x| ^ 4 = x ^ 4 := by rw [pow_abs, abs_of_nonneg (by positivity)]
  rcases le_total |x| 1 with hx | hx
  · have : |x| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg x) hx
    have : 0 ≤ x ^ 4 := by positivity
    linarith
  · have : |x| ^ k ≤ |x| ^ 4 := pow_le_pow_right₀ hx hk
    linarith

theorem Billingsley_Theorem_3_5_proof {ν : ℕ → ProbabilityMeasure ℝ} {ν' : ProbabilityMeasure ℝ}
    (h : Tendsto ν atTop (𝓝 ν')) (C : ℝ)
    (hint : ∀ n, Integrable (fun x : ℝ => x ^ 4) (ν n : Measure ℝ))
    (hC : ∀ n, ∫ x, x ^ 4 ∂(ν n : Measure ℝ) ≤ C) :
    Tendsto (fun n => ∫ x, x ∂(ν n : Measure ℝ)) atTop (𝓝 (∫ x, x ∂(ν' : Measure ℝ))) ∧
    Tendsto (fun n => ∫ x, x ^ 2 ∂(ν n : Measure ℝ)) atTop (𝓝 (∫ x, x ^ 2 ∂(ν' : Measure ℝ))) := by
  -- fourth moment of the limit, via Theorem 3.4 with `p = 4`
  have hC0 : 0 ≤ C := (integral_nonneg (fun x => by positivity)).trans (hC 0)
  have hpow : ∀ x : ℝ, |x| ^ (4 : ℝ) = x ^ 4 := fun x => by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, pow_abs,
      abs_of_nonneg (by positivity)]
  have h34 := Billingsley_Theorem_3_4_proof h 4 (by norm_num)
  simp_rw [hpow] at h34
  have hn : ∀ n, ∫⁻ x, ENNReal.ofReal (x ^ 4) ∂(ν n : Measure ℝ) ≤ ENNReal.ofReal C := by
    intro n
    rw [← ofReal_integral_eq_lintegral_ofReal (hint n)
      (Eventually.of_forall fun x => by positivity)]
    exact ENNReal.ofReal_le_ofReal (hC n)
  have hlim : ∫⁻ x, ENNReal.ofReal (x ^ 4) ∂(ν' : Measure ℝ) ≤ ENNReal.ofReal C :=
    h34.trans (liminf_le_of_frequently_le' (Frequently.of_forall hn))
  have hint' : Integrable (fun x : ℝ => x ^ 4) (ν' : Measure ℝ) := by
    refine ⟨(continuous_pow 4).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x => by positivity)]
    exact hlim.trans_lt ENNReal.ofReal_lt_top
  have hC' : ∫ x, x ^ 4 ∂(ν' : Measure ℝ) ≤ C := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => by positivity)
      (continuous_pow 4).aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hC0 hlim
  constructor
  · have := tendsto_integral_of_moment4 h C hint hC hint' hC' (fun x => x) continuous_id
      (fun μ h4 _ => by simpa using integrable_of_moment4 μ 1 (by norm_num) h4)
      (fun K hK x => by
        rcases le_or_gt |x| K with hx | hx
        · rw [abs_le] at hx
          rw [min_eq_right hx.2, max_eq_right hx.1, sub_self, abs_zero]
          positivity
        · have hK0 : 0 < K := by linarith
          rw [le_div_iff₀ hK0]
          have h1 : |x - max (-K) (min K x)| ≤ |x| := by
            rcases lt_abs.mp hx with hx' | hx'
            · rw [min_eq_left hx'.le, max_eq_right (by linarith), abs_of_nonneg (by linarith),
                abs_of_nonneg (by linarith)]
              linarith
            · rw [min_eq_right (by linarith), max_eq_left (by linarith),
                abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
              linarith
          have hx4 : x ^ 4 = |x| ^ 4 := by rw [pow_abs, abs_of_nonneg (by positivity)]
          rw [hx4]
          have ha : 0 ≤ |x| := abs_nonneg x
          have hx3 : K ≤ |x| ^ 3 := by nlinarith [mul_le_mul hx.le hx.le hK0.le ha]
          calc |x - max (-K) (min K x)| * K ≤ |x| * |x| ^ 3 :=
                mul_le_mul h1 hx3 hK0.le ha
            _ = |x| ^ 4 := by ring)
    simpa using this
  · exact tendsto_integral_of_moment4 h C hint hC hint' hC' (fun x => x ^ 2) (continuous_pow 2)
      (fun μ h4 _ => integrable_of_moment4 μ 2 (by norm_num) h4)
      (fun K hK x => by
        rcases le_or_gt |x| K with hx | hx
        · rw [abs_le] at hx
          rw [min_eq_right hx.2, max_eq_right hx.1, sub_self, abs_zero]
          positivity
        · have hK0 : 0 < K := by linarith
          rw [le_div_iff₀ hK0]
          have hcl : |max (-K) (min K x)| ≤ K := by
            rw [abs_le]; constructor
            · exact le_max_left _ _
            · exact max_le (by linarith) (min_le_left _ _)
          have hcl2 : (max (-K) (min K x)) ^ 2 ≤ K ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hcl 2
          have h1 : |x ^ 2 - (max (-K) (min K x)) ^ 2| ≤ x ^ 2 := by
            rw [abs_le]; constructor <;> nlinarith [sq_nonneg (max (-K) (min K x)), sq_abs x]
          have hx4 : x ^ 4 = x ^ 2 * x ^ 2 := by ring
          rw [hx4]
          have : K ≤ x ^ 2 := by nlinarith [sq_abs x, abs_nonneg x]
          exact mul_le_mul h1 this hK0.le (by positivity))

end RenormalisationCLT.CitedProofs
