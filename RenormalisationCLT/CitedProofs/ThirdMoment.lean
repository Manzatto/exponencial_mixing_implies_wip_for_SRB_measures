import RenormalisationCLT.CitedProofs.Billingsley35

namespace RenormalisationCLT.CitedProofs

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction

/-- Tail estimate: a pointwise bound on the truncation error gives a bound on its integral. -/
private lemma tail_bound (μ : Measure ℝ) (G g h : ℝ → ℝ) (K : ℝ)
    (hgi : Integrable g μ) (hhi : Integrable h μ) (hG : Integrable G μ)
    (hb : ∀ x, |g x - h x| ≤ G x / K) :
    |∫ x, g x ∂μ - ∫ x, h x ∂μ| ≤ (∫ x, G x ∂μ) / K := by
  rw [← integral_sub hgi hhi, ← integral_div]
  calc |∫ x, (g x - h x) ∂μ| ≤ ∫ x, |g x - h x| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ x, G x / K ∂μ := integral_mono (hgi.sub hhi).abs (hG.div_const K) hb

/-- Generic truncation argument. -/
private lemma tendsto_integral_of_moment {ν : ℕ → ProbabilityMeasure ℝ}
    {ν' : ProbabilityMeasure ℝ} (h : Tendsto ν atTop (𝓝 ν')) (C : ℝ) (G : ℝ → ℝ)
    (hint : ∀ n, Integrable G (ν n : Measure ℝ))
    (hC : ∀ n, ∫ x, G x ∂(ν n : Measure ℝ) ≤ C)
    (hint' : Integrable G (ν' : Measure ℝ))
    (hC' : ∫ x, G x ∂(ν' : Measure ℝ) ≤ C)
    (g : ℝ → ℝ) (hg : Continuous g)
    (hgi : ∀ μ : Measure ℝ, Integrable G μ → IsFiniteMeasure μ →
      Integrable g μ)
    (hb : ∀ K : ℝ, 1 ≤ K → ∀ x, |g x - g (max (-K) (min K x))| ≤ G x / K) :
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
  have e1 := tail_bound (ν n : Measure ℝ) G g F K (hgi _ (hint n) inferInstance)
    (F.integrable _) (hint n) (fun x => by rw [hF]; exact hb K hK1 x)
  have e2 := tail_bound (ν' : Measure ℝ) G g F K (hgi _ hint' inferInstance)
    (F.integrable _) hint' (fun x => by rw [hF]; exact hb K hK1 x)
  have e3 := hN n hn
  rw [Real.dist_eq] at e3 ⊢
  have b1 : (∫ x, G x ∂(ν n : Measure ℝ)) / K ≤ C / K :=
    div_le_div_of_nonneg_right (hC n) hK0.le
  have b2 : (∫ x, G x ∂(ν' : Measure ℝ)) / K ≤ C / K :=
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

/-- A uniform third absolute moment bound passes to the limit and gives convergence
of the first two moments. -/
theorem moments_of_tendsto_of_thirdMoment {ν : ℕ → ProbabilityMeasure ℝ}
    {ν' : ProbabilityMeasure ℝ} (h : Tendsto ν atTop (𝓝 ν')) (C : ℝ)
    (hi : ∀ n, Integrable (fun x : ℝ => |x| ^ 3) (ν n : Measure ℝ))
    (hC : ∀ n, ∫ x, |x| ^ 3 ∂(ν n : Measure ℝ) ≤ C) :
    (Integrable (fun x : ℝ => |x| ^ 3) (ν' : Measure ℝ) ∧
      ∫ x, |x| ^ 3 ∂(ν' : Measure ℝ) ≤ C) ∧
    (∀ k : ℕ, 1 ≤ k → k ≤ 2 → Tendsto (fun n => ∫ x, x ^ k ∂(ν n : Measure ℝ))
      atTop (𝓝 (∫ x, x ^ k ∂(ν' : Measure ℝ)))) := by
  have hC0 : 0 ≤ C := (integral_nonneg (fun x => by positivity)).trans (hC 0)
  have h3 := Billingsley_Theorem_3_4_proof h 3 (by norm_num)
  have hp (x : ℝ) : |x| ^ (3 : ℝ) = |x| ^ (3 : ℕ) := by norm_num
  simp_rw [hp] at h3
  have hn n : ∫⁻ x, ENNReal.ofReal (|x| ^ 3) ∂(ν n : Measure ℝ) ≤ ENNReal.ofReal C := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hi n) (Eventually.of_forall fun _ => by positivity)]
    exact ENNReal.ofReal_le_ofReal (hC n)
  have hlim : ∫⁻ x, ENNReal.ofReal (|x| ^ 3) ∂(ν' : Measure ℝ) ≤ ENNReal.ofReal C :=
    h3.trans (liminf_le_of_frequently_le' (Frequently.of_forall hn))
  have hi' : Integrable (fun x : ℝ => |x| ^ 3) (ν' : Measure ℝ) := by
    refine ⟨(continuous_abs.pow 3).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => by positivity)]
    exact hlim.trans_lt ENNReal.ofReal_lt_top
  have hC' : ∫ x, |x| ^ 3 ∂(ν' : Measure ℝ) ≤ C := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => by positivity)
      hi'.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hC0 hlim
  refine ⟨⟨hi', hC'⟩, fun k hk hk2 => ?_⟩
  refine tendsto_integral_of_moment h C (fun x => |x| ^ 3) hi hC hi' hC'
    (fun x => x ^ k) (continuous_pow _) ?_ ?_
  · intro μ hG hFin
    refine Integrable.mono' (hG.add (integrable_const 1)) (continuous_pow k).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_pow]
    change |x| ^ k ≤ |x| ^ 3 + 1
    rcases le_total |x| 1 with hx | hx
    · exact (pow_le_one₀ (abs_nonneg _) hx).trans (by linarith [pow_nonneg (abs_nonneg x) 3] : 1 ≤ |x| ^ 3 + 1)
    · exact (pow_le_pow_right₀ hx (by omega : k ≤ 3)).trans (by linarith : |x| ^ 3 ≤ |x| ^ 3 + 1)
  · intro K hK x
    have hK0 : 0 < K := by linarith
    rcases le_or_gt |x| K with hx | hx
    · rw [abs_le] at hx
      rw [min_eq_right hx.2, max_eq_right hx.1, sub_self, abs_zero]
      positivity
    · let y := max (-K) (min K x)
      have hy : |y| ≤ K := abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
      have hxy : |x ^ k - y ^ k| ≤ |x| ^ k := by
        have hk' : k = 1 ∨ k = 2 := by omega
        rcases hk' with rfl | rfl
        · simp only [pow_one]
          rcases lt_abs.mp hx with h | h
          · rw [show y = K by dsimp [y]; rw [min_eq_left h.le, max_eq_right (by linarith)],
              abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
            linarith
          · rw [show y = -K by dsimp [y]; rw [min_eq_right (by linarith), max_eq_left (by linarith)],
              abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
            linarith
        · rw [← sq_abs x, abs_sub_comm, abs_of_nonpos]
          · nlinarith [sq_nonneg y]
          · have hsq := pow_le_pow_left₀ (abs_nonneg y) (hy.trans hx.le) 2
            simp only [sq_abs] at hsq ⊢
            linarith
      rw [le_div_iff₀ hK0]
      calc |x ^ k - y ^ k| * K ≤ |x| ^ k * |x| :=
            mul_le_mul hxy hx.le hK0.le (by positivity)
        _ = |x| ^ (k + 1) := by rw [pow_succ]
        _ ≤ |x| ^ 3 := pow_le_pow_right₀ (hK.trans hx.le) (by omega)

end RenormalisationCLT.CitedProofs
