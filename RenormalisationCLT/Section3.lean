import RenormalisationCLT.Section2EM

/-!
# Section 3: moments from exponential mixing of pairs

Lemma 3.2 and Corollary 3.3.  Theorem 3.1 (Billingsley) is `Theorem_3_1` in
`RenormalisationCLT.Cited`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

noncomputable section

namespace RenormalisationCLT

variable {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-! ## Auxiliary results for the proof of Lemma 3.2 -/

theorem moment_le_of_tail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : Ω → ℝ} (hY : Measurable Y) (hY0 : ∀ ω, 0 ≤ Y ω) {p q Λ : ℝ} (hp : 0 < p) (hpq : p < q)
    (hΛ : 0 < Λ) (htail : ∀ t : ℝ, Λ < t → μ.real {ω | t < Y ω} ≤ (Λ / t) ^ q) :
    ∫ ω, Y ω ^ p ∂μ ≤ q / (q - p) * Λ ^ p := by
  have hq : 0 < q := hp.trans hpq
  have hqp : 0 < q - p := sub_pos.2 hpq
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω => Real.rpow_nonneg (hY0 ω) p)
    (hY.pow_const p).aestronglyMeasurable]
  apply ENNReal.toReal_le_of_le_ofReal (by positivity)
  rw [lintegral_rpow_eq_lintegral_meas_lt_mul μ (ae_of_all _ hY0) hY.aemeasurable hp]
  have hsplit : Ioi (0:ℝ) = Ioc 0 Λ ∪ Ioi Λ := (Ioc_union_Ioi_eq_Ioi hΛ.le).symm
  rw [hsplit, lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same]
  have h1 : ∫⁻ t in Ioc 0 Λ, μ {a | t < Y a} * ENNReal.ofReal (t ^ (p - 1)) ≤
      ENNReal.ofReal (Λ ^ p / p) := by
    calc _ ≤ ∫⁻ t in Ioc 0 Λ, ENNReal.ofReal (t ^ (p - 1)) := by
          apply lintegral_mono; intro t
          exact (mul_le_mul_of_nonneg_right prob_le_one (zero_le)).trans_eq (one_mul _)
      _ = ENNReal.ofReal (∫ t in Ioc 0 Λ, t ^ (p - 1)) := by
          rw [ofReal_integral_eq_lintegral_ofReal]
          · exact (intervalIntegral.intervalIntegrable_rpow' (by linarith)).1
          · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
            exact Real.rpow_nonneg ht.1.le _
      _ = ENNReal.ofReal (Λ ^ p / p) := by
          rw [← intervalIntegral.integral_of_le hΛ.le, integral_rpow (Or.inl (by linarith))]
          simp [Real.zero_rpow hp.ne']
  have h2 : ∫⁻ t in Ioi Λ, μ {a | t < Y a} * ENNReal.ofReal (t ^ (p - 1)) ≤
      ENNReal.ofReal (Λ ^ p / (q - p)) := by
    calc _ ≤ ∫⁻ t in Ioi Λ, ENNReal.ofReal (Λ ^ q * t ^ (p - 1 - q)) := by
          apply setLIntegral_mono' measurableSet_Ioi
          intro t ht
          have ht0 : 0 < t := hΛ.trans ht
          rw [← ofReal_measureReal, ← ENNReal.ofReal_mul measureReal_nonneg]
          apply ENNReal.ofReal_le_ofReal
          calc μ.real _ * t ^ (p - 1) ≤ (Λ / t) ^ q * t ^ (p - 1) := by
                gcongr; exact htail t ht
            _ = _ := by
                rw [Real.div_rpow hΛ.le ht0.le, Real.rpow_sub ht0 (p - 1) q]
                field_simp
      _ = ENNReal.ofReal (∫ t in Ioi Λ, Λ ^ q * t ^ (p - 1 - q)) := by
          rw [ofReal_integral_eq_lintegral_ofReal]
          · exact (integrableOn_Ioi_rpow_of_lt (by linarith) hΛ).const_mul _
          · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
            have := hΛ.trans ht; positivity
      _ = _ := by
          rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) hΛ]
          congr 1
          have e1 : p - 1 - q + 1 = p - q := by ring
          rw [e1, mul_div_assoc', mul_neg, ← Real.rpow_add hΛ, add_sub_cancel, neg_div,
            ← div_neg, neg_sub]
  calc ENNReal.ofReal p * (_ + _) ≤ ENNReal.ofReal p *
        (ENNReal.ofReal (Λ ^ p / p) + ENNReal.ofReal (Λ ^ p / (q - p))) := by gcongr
    _ = ENNReal.ofReal (p * (Λ ^ p / p + Λ ^ p / (q - p))) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_mul hp.le]
    _ = ENNReal.ofReal (q / (q - p) * Λ ^ p) := by
        congr 1; field_simp; ring

/-- The pointwise dichotomy of Step 3. -/
theorem dichotomy_real {K R0 : ℕ} (hK : 1 ≤ K) (hR0 : 1 ≤ R0) (y : ℕ → ℝ) {T : ℝ}
    (hsum : T < |∑ j ∈ Finset.range K, y j|)
    (hpair : ∀ j j', j < j' → j' < K → R0 ≤ j' - j →
      ¬ (T / (2 * K) < |y j| ∧ T / (2 * K) < |y j'|)) :
    ∃ j < K, T / (2 * R0) < |y j| := by
  classical
  by_contra hcon
  push Not at hcon
  set H := (Finset.range K).filter (fun j => T / (2 * K) < |y j|) with hH
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  have hRpos : (0 : ℝ) < R0 := by exact_mod_cast hR0
  have hcard : H.card ≤ R0 := by
    rcases H.eq_empty_or_nonempty with he | hne
    · simp [he]
    · set j0 := H.min' hne
      have hj0 : j0 ∈ H := H.min'_mem hne
      have hsub : H ⊆ Finset.Ico j0 (j0 + R0) := by
        intro j hj
        have hle : j0 ≤ j := H.min'_le j hj
        simp only [Finset.mem_Ico]
        refine ⟨hle, ?_⟩
        by_contra hlt
        push Not at hlt
        simp only [hH, Finset.mem_filter, Finset.mem_range] at hj hj0
        have hne' : j0 < j := by omega
        exact hpair j0 j hne' hj.1 (by omega) ⟨hj0.2, hj.2⟩
      calc H.card ≤ (Finset.Ico j0 (j0 + R0)).card := Finset.card_le_card hsub
        _ = R0 := by simp
  have hT : 0 ≤ T := by
    have := hcon 0 (by omega)
    have h2 : 0 ≤ T / (2 * R0) := (abs_nonneg _).trans this
    have : (0:ℝ) < 2 * R0 := by positivity
    exact (div_nonneg_iff.1 h2).elim (fun h => h.1) (fun h => absurd h.2 (not_le.2 this))
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.range K)
    (fun j => T / (2 * K) < |y j|) (fun j => |y j|)
  have hA : ∑ j ∈ H, |y j| ≤ H.card * (T / (2 * R0)) := by
    have := Finset.sum_le_card_nsmul H (fun j => |y j|) (T / (2 * R0)) (by
      intro j hj
      simp only [hH, Finset.mem_filter, Finset.mem_range] at hj
      exact hcon j hj.1)
    simpa using this
  have hB : ∑ j ∈ (Finset.range K).filter (fun j => ¬ T / (2 * K) < |y j|), |y j| ≤
      K * (T / (2 * K)) := by
    have := Finset.sum_le_card_nsmul ((Finset.range K).filter (fun j => ¬ T / (2 * K) < |y j|))
      (fun j => |y j|) (T / (2 * K)) (by
      intro j hj
      simp only [Finset.mem_filter] at hj
      exact not_lt.1 hj.2)
    simp only [nsmul_eq_mul] at this
    refine this.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
  have habs := Finset.abs_sum_le_sum_abs (fun j => y j) (Finset.range K)
  have hc : (H.card : ℝ) ≤ R0 := by exact_mod_cast hcard
  have e1 : (H.card : ℝ) * (T / (2 * R0)) ≤ T / 2 := by
    calc _ ≤ (R0 : ℝ) * (T / (2 * R0)) := by gcongr
      _ = T / 2 := by field_simp
  have e2 : (K : ℝ) * (T / (2 * K)) = T / 2 := by field_simp
  rw [← hH] at hsplit
  linarith


theorem HolderNormLE.mono' {X : Type*} [PseudoMetricSpace X] {α : ℝ} {u : X → ℝ} {A B : ℝ}
    (h : HolderNormLE α u A) (hAB : A ≤ B) : HolderNormLE α u B := by
  obtain ⟨a, h', ha, hh, hs, h1, h2⟩ := h
  exact ⟨a, h', ha, hh, hs.trans hAB, h1, h2⟩

theorem continuous_of_holderNormLE {X : Type*} [PseudoMetricSpace X] {α : ℝ} (hα : 0 < α)
    {u : X → ℝ} {A : ℝ} (h : HolderNormLE α u A) : Continuous u := by
  obtain ⟨a, k, -, hk, -, -, h2⟩ := h
  rw [Metric.continuous_iff]
  intro b ε hε
  refine ⟨(ε / (k + 1)) ^ α⁻¹, by positivity, fun x hx => ?_⟩
  rw [Real.dist_eq]
  have hd : dist x b ^ α < ε / (k + 1) := by
    calc dist x b ^ α < ((ε / (k + 1)) ^ α⁻¹) ^ α := Real.rpow_lt_rpow dist_nonneg hx hα
      _ = ε / (k + 1) := Real.rpow_inv_rpow (by positivity) hα.ne'
  have hd0 : 0 ≤ dist x b ^ α := Real.rpow_nonneg dist_nonneg _
  calc |u x - u b| ≤ k * dist x b ^ α := h2 x b
    _ ≤ (k + 1) * dist x b ^ α := by gcongr; linarith
    _ < (k + 1) * (ε / (k + 1)) := by gcongr
    _ = ε := by field_simp

namespace Standing

theorem f_cont (S : Standing M) : Continuous S.f := by
  obtain ⟨A, hA⟩ := S.f_holder
  exact continuous_of_holderNormLE S.α_pos hA

theorem iterate_cont (S : Standing M) (n : ℕ) : Continuous (⇑S.T)^[n] :=
  S.T.continuous.iterate n

theorem Sn_cont (S : Standing M) (n : ℕ) : Continuous (S.Sn n) := by
  show Continuous fun x => ∑ k ∈ Finset.range n, S.f ((⇑S.T)^[k] x)
  exact continuous_finsetSum _ fun k _ => S.f_cont.comp (S.iterate_cont k)

theorem integrable_of_cont (S : Standing M) {g : M → ℝ} (hg : Continuous g) :
    Integrable g S.μ :=
  hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)

theorem abs_Sn_le (S : Standing M) {A : ℝ} (hA : HolderNormLE S.α S.f A) (n : ℕ) (x : M) :
    |S.Sn n x| ≤ n * A := by
  obtain ⟨a, h, ha, hh, hs, h1, -⟩ := hA
  show |∑ k ∈ Finset.range n, S.f ((⇑S.T)^[k] x)| ≤ n * A
  calc _ ≤ ∑ k ∈ Finset.range n, |S.f ((⇑S.T)^[k] x)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range n, A := Finset.sum_le_sum fun k _ => (h1 _).trans (by linarith)
    _ = n * A := by simp

theorem measurableSet_lt_abs (_S : Standing M) {g : M → ℝ} (hg : Continuous g) (τ : ℝ) :
    MeasurableSet {x | τ < |g x|} :=
  (isOpen_lt continuous_const hg.abs).measurableSet

end Standing

/-- A piecewise linear cutoff: `0` on `|y| ≤ θ/2`, `1` on `|y| ≥ θ`, `2/θ`-Lipschitz. -/
def cut (θ y : ℝ) : ℝ := min 1 (max 0 (2 * |y| / θ - 1))

theorem cut_nonneg (θ y : ℝ) : 0 ≤ cut θ y := le_min zero_le_one (le_max_left _ _)

theorem cut_le_one (θ y : ℝ) : cut θ y ≤ 1 := min_le_left _ _

theorem cut_eq_one {θ y : ℝ} (hθ : 0 < θ) (h : θ < |y|) : cut θ y = 1 := by
  unfold cut; apply min_eq_left; apply le_max_of_le_right
  rw [le_sub_iff_add_le, le_div_iff₀ hθ]; linarith

theorem cut_eq_zero {θ y : ℝ} (hθ : 0 < θ) (h : |y| ≤ θ / 2) : cut θ y = 0 := by
  unfold cut
  have : 2 * |y| / θ - 1 ≤ 0 := by
    rw [sub_nonpos, div_le_one hθ]; linarith
  rw [max_eq_left this, min_eq_right zero_le_one]

theorem cut_lip {θ : ℝ} (hθ : 0 < θ) (y y' : ℝ) : |cut θ y - cut θ y'| ≤ 2 / θ * |y - y'| := by
  unfold cut
  calc _ ≤ max |1 - 1| |max 0 (2 * |y| / θ - 1) - max 0 (2 * |y'| / θ - 1)| :=
        abs_min_sub_min_le_max _ _ _ _
    _ = |max (2 * |y| / θ - 1) 0 - max (2 * |y'| / θ - 1) 0| := by
        rw [max_comm 0, max_comm 0]; simp
    _ ≤ |(2 * |y| / θ - 1) - (2 * |y'| / θ - 1)| := abs_max_sub_max_le_abs _ _ _
    _ = 2 / θ * |(|y| - |y'|)| := by
        rw [show (2 * |y| / θ - 1) - (2 * |y'| / θ - 1) = 2 / θ * (|y| - |y'|) by ring, abs_mul,
          abs_of_pos (by positivity : (0:ℝ) < 2 / θ)]
    _ ≤ 2 / θ * |y - y'| := 
        mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub y y') (by positivity)

theorem cut_cont (θ : ℝ) : Continuous (cut θ) := by unfold cut; fun_prop

namespace Standing

theorem holder_cut (S : Standing M) {A : ℝ} (hA : HolderNormLE S.α S.f A) {m : ℕ} (hm : 1 ≤ m)
    {θ : ℝ} (hθ : 0 < θ) :
    HolderNormLE S.α (fun x => cut θ (S.Sn m x)) (1 + 2 / θ * (S.L ^ m * A)) := by
  obtain ⟨a, h, ha, hh, hs, -, h2⟩ := (Lemma_2_4 S.toEMSystem hA m hm).2.2
  refine ⟨1, 2 / θ * h, zero_le_one, by positivity, ?_, fun x => ?_, fun x y => ?_⟩
  · have : h ≤ S.L ^ m * A := by linarith
    gcongr
  · rw [abs_of_nonneg (cut_nonneg _ _)]; exact cut_le_one _ _
  · calc _ ≤ 2 / θ * |S.Sn m x - S.Sn m y| := cut_lip hθ _ _
      _ ≤ 2 / θ * (h * dist x y ^ S.α) := by gcongr; exact h2 x y
      _ = _ := by ring

theorem integral_cut_le (S : Standing M) {m : ℕ} {θ : ℝ} (hθ : 0 < θ) :
    ∫ x, cut θ (S.Sn m x) ∂S.μ ≤ S.μ.real {x | θ / 2 < |S.Sn m x|} := by
  have hm := S.measurableSet_lt_abs (S.Sn_cont m) (θ / 2)
  rw [← integral_indicator_one hm]
  apply integral_mono (S.integrable_of_cont ((cut_cont θ).comp (S.Sn_cont m)))
    ((integrable_const (1:ℝ)).indicator hm)
  intro x
  show cut θ (S.Sn m x) ≤ _
  by_cases hx : θ / 2 < |S.Sn m x|
  · rw [indicator_of_mem (show x ∈ {x | θ / 2 < |S.Sn m x|} from hx)]
    exact cut_le_one _ _
  · rw [cut_eq_zero hθ (not_lt.1 hx)]
    exact indicator_nonneg (fun _ _ => zero_le_one) _

/-- Step 3 of the proof of Lemma 3.2: the pair bound via (EM). -/
theorem pair_bound (S : Standing M) {A : ℝ} (hA : HolderNormLE S.α S.f A) {m1 m2 r1 k : ℕ}
    (hm1 : 1 ≤ m1) (hm2 : 1 ≤ m2) (hk : 1 ≤ k) {θ : ℝ} (hθ : 0 < θ) :
    S.μ.real {x | θ < |S.Sn m1 ((⇑S.T)^[r1] x)| ∧ θ < |S.Sn m2 ((⇑S.T)^[k + r1] x)|} ≤
      S.μ.real {x | θ / 2 < |S.Sn m1 x|} * S.μ.real {x | θ / 2 < |S.Sn m2 x|} +
      |S.C₀| * Real.exp (-S.c * k) * (1 + 2 / θ * (S.L ^ m1 * A)) *
        (1 + 2 / θ * (S.L ^ m2 * A)) := by
  set b1 : M → ℝ := fun x => cut θ (S.Sn m1 x) with hb1
  set b2 : M → ℝ := fun x => cut θ (S.Sn m2 x) with hb2
  have hb1c : Continuous b1 := (cut_cont θ).comp (S.Sn_cont m1)
  have hb2c : Continuous b2 := (cut_cont θ).comp (S.Sn_cont m2)
  have hTc := S.iterate_cont
  set E := {x | θ < |S.Sn m1 ((⇑S.T)^[r1] x)| ∧ θ < |S.Sn m2 ((⇑S.T)^[k + r1] x)|} with hE
  have hEm : MeasurableSet E := by
    apply IsOpen.measurableSet
    exact (isOpen_lt continuous_const ((S.Sn_cont m1).comp (hTc r1)).abs).inter
      (isOpen_lt continuous_const ((S.Sn_cont m2).comp (hTc (k + r1))).abs)
  have hsa : S.μ.real E ≤ ∫ x, b1 ((⇑S.T)^[r1] x) * b2 ((⇑S.T)^[k + r1] x) ∂S.μ := by
    rw [← integral_indicator_one hEm]
    apply integral_mono ((integrable_const (1:ℝ)).indicator hEm)
      (S.integrable_of_cont ((hb1c.comp (hTc r1)).mul (hb2c.comp (hTc (k + r1)))))
    intro x
    show _ ≤ b1 ((⇑S.T)^[r1] x) * b2 ((⇑S.T)^[k + r1] x)
    by_cases hx : x ∈ E
    · rw [indicator_of_mem hx]
      simp only [hb1, hb2]
      rw [cut_eq_one hθ hx.1, cut_eq_one hθ hx.2, one_mul]
    · rw [indicator_of_notMem hx]
      exact mul_nonneg (cut_nonneg _ _) (cut_nonneg _ _)
  have hsb : ∫ x, b1 ((⇑S.T)^[r1] x) * b2 ((⇑S.T)^[k + r1] x) ∂S.μ =
      ∫ y, b1 y * b2 ((⇑S.T)^[k] y) ∂S.μ := by
    have : (fun x => b1 ((⇑S.T)^[r1] x) * b2 ((⇑S.T)^[k + r1] x)) =
        (fun y => b1 y * b2 ((⇑S.T)^[k] y)) ∘ (⇑S.T)^[r1] := by
      funext x; simp only [Function.comp_apply, Function.iterate_add_apply]
    rw [this]
    have h := integral_map (μ := S.μ) (hTc r1).measurable.aemeasurable
      (f := fun y => b1 y * b2 ((⇑S.T)^[k] y)) (by
        rw [(S.inv.iterate r1).map_eq]
        exact (hb1c.mul (hb2c.comp (hTc k))).aestronglyMeasurable)
    rw [(S.inv.iterate r1).map_eq] at h
    exact h.symm
  have hem := S.em b1 b2 _ _ (S.holder_cut hA hm1 hθ) (S.holder_cut hA hm2 hθ) k hk
  have hpos : 0 ≤ Real.exp (-S.c * k) * (1 + 2 / θ * (S.L ^ m1 * A)) *
      (1 + 2 / θ * (S.L ^ m2 * A)) := by
    have h1 := (S.holder_cut hA hm1 hθ)
    have h2 := (S.holder_cut hA hm2 hθ)
    obtain ⟨a1, c1, ha1, hc1, hs1, -⟩ := h1
    obtain ⟨a2, c2, ha2, hc2, hs2, -⟩ := h2
    have : 0 ≤ 1 + 2 / θ * (S.L ^ m1 * A) := by linarith
    have : 0 ≤ 1 + 2 / θ * (S.L ^ m2 * A) := by linarith
    positivity
  have hsc : ∫ y, b1 y * b2 ((⇑S.T)^[k] y) ∂S.μ ≤ (∫ y, b1 y ∂S.μ) * (∫ y, b2 y ∂S.μ) +
      |S.C₀| * Real.exp (-S.c * k) * (1 + 2 / θ * (S.L ^ m1 * A)) *
        (1 + 2 / θ * (S.L ^ m2 * A)) := by
    have h := (abs_le.1 hem).2
    have : S.C₀ * Real.exp (-S.c * k) * (1 + 2 / θ * (S.L ^ m1 * A)) *
        (1 + 2 / θ * (S.L ^ m2 * A)) ≤ |S.C₀| * Real.exp (-S.c * k) *
        (1 + 2 / θ * (S.L ^ m1 * A)) * (1 + 2 / θ * (S.L ^ m2 * A)) := by
      simp only [mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_abs_self _) (by simpa only [mul_assoc] using hpos)
    linarith
  have hd1 : ∫ y, b1 y ∂S.μ ≤ S.μ.real {x | θ / 2 < |S.Sn m1 x|} := S.integral_cut_le hθ
  have hd2 : ∫ y, b2 y ∂S.μ ≤ S.μ.real {x | θ / 2 < |S.Sn m2 x|} := S.integral_cut_le hθ
  have hn1 : 0 ≤ ∫ y, b1 y ∂S.μ := integral_nonneg fun _ => cut_nonneg _ _
  have hprod := mul_le_mul hd1 hd2 (integral_nonneg fun _ => cut_nonneg _ _) measureReal_nonneg
  linarith

end Standing

/-- Birkhoff sums along consecutive blocks. -/
theorem birkhoffSum_blocks {α : Type*} (T : α → α) (g : α → ℝ) (r : ℕ → ℕ) (hr0 : r 0 = 0)
    (hmono : Monotone r) (m : ℕ) (x : α) :
    birkhoffSum T g (r m) x =
      ∑ j ∈ Finset.range m, birkhoffSum T g (r (j + 1) - r j) (T^[r j] x) := by
  induction m with
  | zero => simp [hr0]
  | succ m ih =>
    rw [Finset.sum_range_succ, ← ih, ← birkhoffSum_add_right_apply,
      Nat.add_sub_cancel' (hmono (Nat.le_succ m))]

theorem block_gap (n K j j' : ℕ) (h : j ≤ j') :
    (j' - j) * (n / K) ≤ j' * n / K - j * n / K := by
  have h1 : j' * n = j * n + (j' - j) * n := by rw [← Nat.add_mul, Nat.add_sub_cancel' h]
  have h2 : (j * n) / K + ((j' - j) * n) / K ≤ (j * n + (j' - j) * n) / K :=
    Nat.div_add_div_le_add_div
  have h3 := Nat.mul_div_le_mul_div_assoc (j' - j) n K
  rw [h1]
  generalize (j * n + (j' - j) * n) / K = c at *
  generalize (j' - j) * n / K = d at *
  generalize j * n / K = a at *
  generalize (j' - j) * (n / K) = e at *
  omega

theorem block_len_le (n K j : ℕ) (hK : 0 < K) :
    (j + 1) * n / K - j * n / K ≤ n / K + 1 := by
  have h1 : (j + 1) * n = j * n + n := by ring
  have h2 := Nat.add_div (a := j * n) (b := n) hK
  rw [h1]
  generalize (j * n + n) / K = c at *
  generalize j * n / K = a at *
  generalize n / K = b at *
  split_ifs at h2 <;> omega


/-! ### Numerical lemmas for Steps 3–6 -/

theorem num_single {K R0 σ : ℕ} (hR0 : 1 ≤ R0) (hK : 128 * R0 ^ 4 ≤ K) (hσ : 1 ≤ σ)
    {len n τ B2 : ℝ}
    (hlen : 0 ≤ len) (hKlen : (K : ℝ) * len ≤ 2 * n) (hτ : 0 < τ) (hB2 : 0 ≤ B2) :
    B2 * len ^ (2 * σ) / (τ / (2 * R0)) ^ (4 * σ) ≤ B2 * n ^ (2 * σ) / τ ^ (4 * σ) / (2 * K) := by
  have hR : (1 : ℝ) ≤ R0 := by exact_mod_cast hR0
  have hKr : 128 * (R0 : ℝ) ^ 4 ≤ K := by exact_mod_cast hK
  have hK1 : (1 : ℝ) ≤ K := by nlinarith [pow_le_pow_left₀ zero_le_one hR 4]
  have hn : 0 ≤ n := by nlinarith
  -- the key inequality
  have hKK : 2 * (K : ℝ) * (64 * (R0 : ℝ) ^ 4) ^ σ ≤ ((K : ℝ) ^ 2) ^ σ := by
    · obtain ⟨s, rfl⟩ : ∃ s, σ = s + 1 := ⟨σ - 1, by omega⟩
      have h1 : 64 * (R0 : ℝ) ^ 4 ≤ (K : ℝ) ^ 2 := by nlinarith
      have h2 : 2 * (K : ℝ) * (64 * (R0 : ℝ) ^ 4) ≤ (K : ℝ) ^ 2 := by nlinarith
      rw [pow_succ, pow_succ]
      calc 2 * (K : ℝ) * ((64 * (R0 : ℝ) ^ 4) ^ s * (64 * (R0 : ℝ) ^ 4))
          = (64 * (R0 : ℝ) ^ 4) ^ s * (2 * (K : ℝ) * (64 * (R0 : ℝ) ^ 4)) := by ring
        _ ≤ ((K : ℝ) ^ 2) ^ s * (K : ℝ) ^ 2 := by gcongr
  have key : len ^ (2 * σ) * (2 * R0) ^ (4 * σ) * (2 * K) ≤ n ^ (2 * σ) := by
    have hKpos : (0 : ℝ) < ((K : ℝ) ^ 2) ^ σ := by positivity
    refine le_of_mul_le_mul_right ?_ hKpos
    have h3 : ((K : ℝ) * len) ^ (2 * σ) ≤ (2 * n) ^ (2 * σ) :=
      pow_le_pow_left₀ (by positivity) hKlen _
    calc len ^ (2 * σ) * (2 * R0) ^ (4 * σ) * (2 * K) * ((K : ℝ) ^ 2) ^ σ
        = ((K : ℝ) * len) ^ (2 * σ) * (2 * R0) ^ (4 * σ) * (2 * K) := by ring
      _ ≤ (2 * n) ^ (2 * σ) * (2 * R0) ^ (4 * σ) * (2 * K) := by gcongr
      _ = n ^ (2 * σ) * (2 * (K : ℝ) * (64 * (R0 : ℝ) ^ 4) ^ σ) := by
          have : (2 * n) ^ (2 * σ) * (2 * (R0 : ℝ)) ^ (4 * σ) = n ^ (2 * σ) * (64 * (R0 : ℝ) ^ 4) ^ σ := by
            rw [pow_mul, pow_mul, pow_mul, ← mul_pow, ← mul_pow]; congr 1; ring
          rw [this]; ring
      _ ≤ n ^ (2 * σ) * ((K : ℝ) ^ 2) ^ σ := by gcongr
  have hRpos : (0 : ℝ) < R0 := by linarith
  rw [div_pow, div_div_eq_mul_div, div_div, le_div_iff₀ (by positivity)]
  calc B2 * len ^ (2 * σ) * (2 * R0) ^ (4 * σ) / τ ^ (4 * σ) * (τ ^ (4 * σ) * (2 * K))
      = B2 * (len ^ (2 * σ) * (2 * R0) ^ (4 * σ) * (2 * K)) := by
        field_simp
    _ ≤ B2 * n ^ (2 * σ) := by gcongr

theorem num_pairmean {K σ : ℕ} (hK : 1 ≤ K) {m n τ Bσ : ℝ} (hm : 0 ≤ m)
    (hKm : (K : ℝ) * m ≤ 2 * n) (hτ : 0 < τ) (hB : 0 ≤ Bσ) :
    Bσ * m ^ σ / (τ / (2 * K) / 2) ^ (2 * σ) ≤ Bσ * (32 * K * n) ^ σ / τ ^ (2 * σ) := by
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  obtain ⟨a, ha, rfl⟩ : ∃ a, 0 < a ∧ τ = 4 * K * a := ⟨τ / (4 * K), by positivity, by field_simp⟩
  have e : 4 * (K : ℝ) * a / (2 * K) / 2 = a := by field_simp; ring
  rw [e, pow_mul a, pow_mul (4 * (K : ℝ) * a), show (4 * (K : ℝ) * a) ^ 2 = 16 * K ^ 2 * a ^ 2 by ring,
    div_le_div_iff₀ (by positivity) (by positivity)]
  calc Bσ * m ^ σ * (16 * (K : ℝ) ^ 2 * a ^ 2) ^ σ
      = Bσ * (16 * (K : ℝ) ^ 2 * m) ^ σ * (a ^ 2) ^ σ := by
        rw [mul_pow (16 * (K : ℝ) ^ 2) (a ^ 2), mul_pow (16 * (K : ℝ) ^ 2) m]; ring
    _ ≤ Bσ * (32 * K * n) ^ σ * (a ^ 2) ^ σ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply mul_le_mul_of_nonneg_left _ hB
        apply pow_le_pow_left₀ (by positivity)
        nlinarith


theorem num_mix {C0 c L A τ : ℝ} {K R0 n ℓ k m1 m2 σ : ℕ} (hc : 0 < c) (hL : 1 ≤ L) (hA : 1 ≤ A)
    (hK : 1 ≤ K) (hn : 1 ≤ n) (hτ : 0 < τ) (hτn : τ < A * n)
    (hcR : Real.exp 1 * L ^ 4 ≤ c * R0) (hk : R0 * ℓ ≤ k) (hm1 : m1 ≤ 2 * ℓ) (hm2 : m2 ≤ 2 * ℓ)
    (hnℓ : n ≤ 2 * K * ℓ) (hσ : 1 ≤ σ) :
    |C0| * Real.exp (-c * k) * (1 + 2 / (τ / (2 * K)) * (L ^ m1 * A)) *
        (1 + 2 / (τ / (2 * K)) * (L ^ m2 * A)) ≤
      25 * K ^ 2 * |C0| * A ^ (4 * σ + 2) * (4 * K * σ) ^ (2 * σ) * n ^ (2 * σ) / τ ^ (4 * σ) := by
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set G := L ^ (2 * ℓ) * A with hG
  have hL1 : 1 ≤ L ^ (2 * ℓ) := one_le_pow₀ hL
  have hAG : A ≤ G := by nlinarith
  have hfac : ∀ m : ℕ, m ≤ 2 * ℓ → 0 ≤ 1 + 2 / (τ / (2 * K)) * (L ^ m * A) ∧
      1 + 2 / (τ / (2 * K)) * (L ^ m * A) ≤ 5 * K * G * n / τ := by
    intro m hm
    have hLm : L ^ m * A ≤ G := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL hm) (by linarith)
    have hLm0 : 0 ≤ L ^ m * A := by positivity
    have e : 1 + 2 / (τ / (2 * K)) * (L ^ m * A) = (τ + 4 * K * (L ^ m * A)) / τ := by
      field_simp; ring
    rw [e]
    refine ⟨by positivity, ?_⟩
    rw [div_le_div_iff_of_pos_right hτ]
    have h1 : A * n ≤ K * G * n := by
      have : A ≤ K * G := by nlinarith
      nlinarith
    have h2 : 4 * K * (L ^ m * A) ≤ 4 * K * G * n := by
      have : 4 * (K : ℝ) * (L ^ m * A) ≤ 4 * K * G := by nlinarith
      nlinarith
    nlinarith
  obtain ⟨h10, h11⟩ := hfac m1 hm1
  obtain ⟨h20, h21⟩ := hfac m2 hm2
  -- exponential factor
  have hexp : Real.exp (-c * k) * (L ^ (2 * ℓ)) ^ 2 ≤ Real.exp (-ℓ) := by
    have hk' : (R0 : ℝ) * ℓ ≤ k := by exact_mod_cast hk
    have e1 : Real.exp (-c * k) ≤ Real.exp (-c * R0) ^ ℓ := by
      rw [← Real.exp_nat_mul]; apply Real.exp_le_exp.2; nlinarith
    have e2 : Real.exp (-c * R0) * L ^ 4 ≤ Real.exp (-1) := by
      have : L ^ 4 ≤ Real.exp (c * R0 - 1) := by
        have h1 : L ^ 4 ≤ Real.exp 1 * L ^ 4 := by
          have := Real.add_one_le_exp 1
          nlinarith [pow_nonneg (show (0:ℝ) ≤ L by linarith) 4]
        have h2 := Real.add_one_le_exp (c * R0 - 1)
        linarith
      calc Real.exp (-c * R0) * L ^ 4 ≤ Real.exp (-c * R0) * Real.exp (c * R0 - 1) := by gcongr
        _ = Real.exp (-1) := by rw [← Real.exp_add]; ring_nf
    calc Real.exp (-c * k) * (L ^ (2 * ℓ)) ^ 2 ≤ Real.exp (-c * R0) ^ ℓ * (L ^ 4) ^ ℓ := by
          rw [← pow_mul, ← pow_mul, show 2 * ℓ * 2 = 4 * ℓ by ring]
          gcongr
      _ = (Real.exp (-c * R0) * L ^ 4) ^ ℓ := by rw [mul_pow]
      _ ≤ Real.exp (-1) ^ ℓ := by gcongr
      _ = Real.exp (-ℓ) := by rw [← Real.exp_nat_mul]; ring_nf
  -- polynomial factor
  have hpoly : (n : ℝ) ^ (2 * σ) * Real.exp (-ℓ) ≤ (4 * K * σ) ^ (2 * σ) := by
    have hℓ0 : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg _
    have f1 : (ℓ : ℝ) ^ (2 * σ) ≤ (2 * σ : ℝ) ^ (2 * σ) * Real.exp ℓ := by
      have := Real.pow_div_factorial_le_exp (ℓ : ℝ) hℓ0 (2 * σ)
      have hf : ((2 * σ).factorial : ℝ) ≤ (2 * σ : ℝ) ^ (2 * σ) := by
        exact_mod_cast Nat.factorial_le_pow (2 * σ)
      have hfpos : (0 : ℝ) < (2 * σ).factorial := by exact_mod_cast Nat.factorial_pos _
      rw [div_le_iff₀ hfpos] at this
      calc (ℓ : ℝ) ^ (2 * σ) ≤ Real.exp ℓ * (2 * σ).factorial := this
        _ ≤ Real.exp ℓ * (2 * σ : ℝ) ^ (2 * σ) := by gcongr
        _ = _ := by ring
    have f2 : (n : ℝ) ^ (2 * σ) ≤ (2 * K : ℝ) ^ (2 * σ) * (ℓ : ℝ) ^ (2 * σ) := by
      rw [← mul_pow]; apply pow_le_pow_left₀ (by positivity); exact_mod_cast hnℓ
    calc (n : ℝ) ^ (2 * σ) * Real.exp (-ℓ) ≤
        (2 * K : ℝ) ^ (2 * σ) * ((2 * σ : ℝ) ^ (2 * σ) * Real.exp ℓ) * Real.exp (-ℓ) := by
          gcongr; exact f2.trans (by gcongr)
      _ = (4 * K * σ) ^ (2 * σ) := by
          rw [mul_assoc, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one,
            ← mul_pow]; ring_nf
  -- (n/τ)^2 bound
  have hτpow : ((n : ℝ) / τ) ^ 2 ≤ A ^ (4 * σ) * (n : ℝ) ^ (4 * σ) / τ ^ (4 * σ) := by
    have h1 : 1 ≤ A * n / τ := by rw [le_div_iff₀ hτ]; linarith
    calc ((n : ℝ) / τ) ^ 2 ≤ (A * n / τ) ^ 2 := by
          gcongr; nlinarith
      _ ≤ (A * n / τ) ^ (4 * σ) := pow_le_pow_right₀ h1 (by omega)
      _ = _ := by rw [div_pow, mul_pow]
  have hC := abs_nonneg C0
  calc |C0| * Real.exp (-c * k) * (1 + 2 / (τ / (2 * K)) * (L ^ m1 * A)) *
        (1 + 2 / (τ / (2 * K)) * (L ^ m2 * A))
      ≤ |C0| * Real.exp (-c * k) * (5 * K * G * n / τ) * (5 * K * G * n / τ) := by
        gcongr
    _ = 25 * K ^ 2 * |C0| * A ^ 2 * (Real.exp (-c * k) * (L ^ (2 * ℓ)) ^ 2) * ((n : ℝ) / τ) ^ 2 := by
        rw [hG]; ring
    _ ≤ 25 * K ^ 2 * |C0| * A ^ 2 * Real.exp (-ℓ) *
          (A ^ (4 * σ) * (n : ℝ) ^ (4 * σ) / τ ^ (4 * σ)) := by
        gcongr
    _ = 25 * K ^ 2 * |C0| * A ^ (4 * σ + 2) * ((n : ℝ) ^ (2 * σ) * Real.exp (-ℓ)) *
          n ^ (2 * σ) / τ ^ (4 * σ) := by
        rw [show 4 * σ = 2 * σ + 2 * σ by ring, pow_add (n : ℝ)]; ring
    _ ≤ _ := by gcongr

/-- The ansatz `B_s = δ (H² s^{2ρ})^s` of Step 6. -/
def Bans (K ρ : ℕ) (H : ℝ) (s : ℕ) : ℝ := 1 / (8 * (K : ℝ) ^ 2) * (H ^ 2 * (s : ℝ) ^ (2 * ρ)) ^ s

theorem Bans_nonneg (K ρ : ℕ) (H : ℝ) (s : ℕ) : 0 ≤ Bans K ρ H s := by unfold Bans; positivity

theorem num_ansatz {K ρ : ℕ} (hK : 1 ≤ K) (hρ1 : 1 ≤ ρ) (hρ : 32 * K ≤ 4 ^ ρ) {A C V H : ℝ}
    (hA : 1 ≤ A) (hC : 0 ≤ C)
    (hH : 1 + 8 * K ^ 2 * |V| + (1600 * K ^ 6 * C * A ^ 2 + 1) * (16 * K ^ 2 * A ^ 4) +
      8 * K ^ 6 * A ^ 4 ≤ H) :
    V ≤ Bans K ρ H 1 ∧ ∀ σ : ℕ, 1 ≤ σ → (A * K) ^ (4 * σ) ≤ Bans K ρ H (2 * σ) ∧
      2 * K ^ 2 * (Bans K ρ H σ ^ 2 * (32 * K) ^ (2 * σ) +
        25 * K ^ 2 * C * A ^ (4 * σ + 2) * (4 * K * σ) ^ (2 * σ)) ≤ Bans K ρ H (2 * σ) := by
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hK0 : (0 : ℝ) ≤ K := by linarith
  have ht1 : 0 ≤ 8 * (K : ℝ) ^ 2 * |V| := by positivity
  have ht2 : 0 ≤ (1600 * (K : ℝ) ^ 6 * C * A ^ 2 + 1) * (16 * K ^ 2 * A ^ 4) := by positivity
  have ht3 : 0 ≤ 8 * (K : ℝ) ^ 6 * A ^ 4 := by positivity
  have hH1 : 1 ≤ H := by linarith
  have hH4 : H ≤ H ^ 4 := le_self_pow₀ hH1 (by norm_num)
  have hH2 : H ≤ H ^ 2 := le_self_pow₀ hH1 (by norm_num)
  set δ : ℝ := 1 / (8 * (K : ℝ) ^ 2) with hδ
  have hδpos : 0 < δ := by positivity
  refine ⟨?_, fun σ hσ => ?_⟩
  · simp only [Bans, Nat.cast_one, one_pow, mul_one, pow_one]
    rw [← hδ]
    have : 8 * (K : ℝ) ^ 2 * V ≤ H ^ 2 := by
      have : 8 * (K : ℝ) ^ 2 * V ≤ 8 * K ^ 2 * |V| := by gcongr; exact le_abs_self V
      linarith
    rw [hδ, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]; linarith
  have hσr : (1 : ℝ) ≤ σ := by exact_mod_cast hσ
  have eB2 : Bans K ρ H (2 * σ) = δ * (H ^ 4 * (2 : ℝ) ^ (4 * ρ) * (σ : ℝ) ^ (4 * ρ)) ^ σ := by
    simp only [Bans]; rw [← hδ]; push_cast; ring
  have eBσ : Bans K ρ H σ ^ 2 * (32 * K) ^ (2 * σ) =
      δ ^ 2 * (H ^ 4 * (σ : ℝ) ^ (4 * ρ) * (32 * K) ^ 2) ^ σ := by
    simp only [Bans]; rw [← hδ]; generalize (32 : ℝ) * K = W; ring
  have hσ4 : (1 : ℝ) ≤ (σ : ℝ) ^ (4 * ρ) := one_le_pow₀ hσr
  have h24 : (1 : ℝ) ≤ (2 : ℝ) ^ (4 * ρ) := one_le_pow₀ (by norm_num)
  set X := H ^ 4 * (2 : ℝ) ^ (4 * ρ) * (σ : ℝ) ^ (4 * ρ) with hX
  have hBig : 0 ≤ X ^ σ := by positivity
  have hXH : H ^ 4 * (σ : ℝ) ^ 2 ≤ X := by
    have : (σ : ℝ) ^ 2 ≤ (σ : ℝ) ^ (4 * ρ) := pow_le_pow_right₀ hσr (by omega)
    have h4 : 0 ≤ H ^ 4 := by positivity
    calc H ^ 4 * (σ : ℝ) ^ 2 ≤ H ^ 4 * (σ : ℝ) ^ (4 * ρ) := by gcongr
      _ = H ^ 4 * 1 * (σ : ℝ) ^ (4 * ρ) := by ring
      _ ≤ X := by rw [hX]; gcongr
  refine ⟨?_, ?_⟩
  · rw [eB2]
    have e1 : (A * K) ^ (4 * σ) = ((A * K) ^ 4) ^ σ := pow_mul _ 4 σ
    have h1 : (8 * (K : ℝ) ^ 2) * (A * K) ^ 4 ≤ X := by
      have : (8 * (K : ℝ) ^ 2) * (A * K) ^ 4 ≤ H := by
        have : (8 * (K : ℝ) ^ 2) * (A * K) ^ 4 = 8 * (K : ℝ) ^ 6 * A ^ 4 := by ring
        linarith
      calc _ ≤ H ^ 4 := this.trans hH4
        _ = H ^ 4 * 1 * 1 := by ring
        _ ≤ X := by rw [hX]; gcongr
    have h8 : (1 : ℝ) ≤ 8 * (K : ℝ) ^ 2 := by nlinarith
    calc (A * K) ^ (4 * σ) = δ * ((8 * (K : ℝ) ^ 2) * ((A * K) ^ 4) ^ σ) := by
          rw [e1, hδ]; field_simp
      _ ≤ δ * ((8 * (K : ℝ) ^ 2) ^ σ * ((A * K) ^ 4) ^ σ) := by
          gcongr; exact le_self_pow₀ h8 (by omega)
      _ = δ * ((8 * (K : ℝ) ^ 2) * (A * K) ^ 4) ^ σ := by rw [mul_pow (8 * (K : ℝ) ^ 2)]
      _ ≤ _ := by gcongr
  · rw [eBσ, eB2]
    have hKρ : (32 * (K : ℝ)) ^ 2 ≤ (2 : ℝ) ^ (4 * ρ) := by
      have : (32 * (K : ℝ)) ≤ (4 : ℝ) ^ ρ := by exact_mod_cast hρ
      calc (32 * (K : ℝ)) ^ 2 ≤ ((4 : ℝ) ^ ρ) ^ 2 := by gcongr
        _ = (2 : ℝ) ^ (4 * ρ) := by
          rw [← pow_mul, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]; ring_nf
    have pa : 2 * (K : ℝ) ^ 2 * (δ ^ 2 * (H ^ 4 * (σ : ℝ) ^ (4 * ρ) * (32 * K) ^ 2) ^ σ) ≤
        δ / 4 * X ^ σ := by
      have e : 2 * (K : ℝ) ^ 2 * δ = 1 / 4 := by rw [hδ]; field_simp; ring
      calc 2 * (K : ℝ) ^ 2 * (δ ^ 2 * (H ^ 4 * (σ : ℝ) ^ (4 * ρ) * (32 * K) ^ 2) ^ σ)
          = (2 * (K : ℝ) ^ 2 * δ) * δ * (H ^ 4 * (σ : ℝ) ^ (4 * ρ) * (32 * K) ^ 2) ^ σ := by ring
        _ ≤ (1 / 4) * δ * X ^ σ := by
          rw [e]; gcongr
          calc H ^ 4 * (σ : ℝ) ^ (4 * ρ) * (32 * K) ^ 2 ≤ H ^ 4 * (σ : ℝ) ^ (4 * ρ) * 2 ^ (4 * ρ) := by
                gcongr
            _ = X := by rw [hX]; ring
        _ = δ / 4 * X ^ σ := by ring
    have pb : 2 * (K : ℝ) ^ 2 * (25 * K ^ 2 * C * A ^ (4 * σ + 2) * (4 * K * σ) ^ (2 * σ)) ≤
        δ / 4 * X ^ σ := by
      set Q : ℝ := 16 * K ^ 2 * A ^ 4 with hQ
      set P : ℝ := 1600 * K ^ 6 * C * A ^ 2 with hP
      have hP0 : 0 ≤ P := by positivity
      have hQ0 : 0 ≤ Q := by positivity
      have e1 : 2 * (K : ℝ) ^ 2 * (25 * K ^ 2 * C * A ^ (4 * σ + 2) * (4 * K * σ) ^ (2 * σ)) =
          δ / 4 * (P * (Q * (σ : ℝ) ^ 2) ^ σ) := by
        have h4 : (4 * (K : ℝ) * σ) ^ (2 * σ) = (16 * (K : ℝ) ^ 2 * (σ : ℝ) ^ 2) ^ σ := by
          rw [pow_mul]; congr 1; ring
        have hA' : A ^ (4 * σ + 2) = A ^ 2 * (A ^ 4) ^ σ := by rw [pow_add, pow_mul]; ring
        rw [h4, hA', show Q * (σ : ℝ) ^ 2 = A ^ 4 * (16 * (K : ℝ) ^ 2 * (σ : ℝ) ^ 2) by rw [hQ]; ring,
          mul_pow (A ^ 4), hδ, hP]
        generalize (A ^ 4) ^ σ = Y1
        generalize (16 * (K : ℝ) ^ 2 * (σ : ℝ) ^ 2) ^ σ = Y2
        field_simp; ring
      rw [e1]
      gcongr
      have hHPQ : (P + 1) * Q ≤ H ^ 4 := by
        have : (P + 1) * Q ≤ H := by rw [hP, hQ]; linarith
        linarith
      calc P * (Q * (σ : ℝ) ^ 2) ^ σ ≤ (P + 1) * (Q * (σ : ℝ) ^ 2) ^ σ := by
            gcongr; linarith
        _ ≤ (P + 1) ^ σ * (Q * (σ : ℝ) ^ 2) ^ σ := by
            gcongr; exact le_self_pow₀ (by linarith) (by omega)
        _ = ((P + 1) * Q * (σ : ℝ) ^ 2) ^ σ := by rw [← mul_pow]; ring
        _ ≤ (H ^ 4 * (σ : ℝ) ^ 2) ^ σ := by gcongr
        _ ≤ X ^ σ := by gcongr
    have hδX : 0 ≤ δ * X ^ σ := by positivity
    nlinarith


namespace Standing

/-- Step 1: the variance bound and Chebyshev's inequality. -/
theorem tail_base (S : Standing M) :
    ∀ n : ℕ, 1 ≤ n → ∀ τ : ℝ, 0 < τ → S.μ.real {x | τ < |S.Sn n x|} ≤
      (|S.corr 0| + 2 * ∑' i : ℕ, |S.corr (i + 1)|) * n ^ 1 / τ ^ (2 * 1) := by
  intro n hn τ hτ
  have hV := (Lemma_2_6 S).2.2.1 n hn
  have hint : Integrable (fun x => S.Sn n x ^ 2) S.μ := S.integrable_of_cont ((S.Sn_cont n).pow 2)
  have hmk := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun x => sq_nonneg (S.Sn n x)) hint (τ ^ 2)
  have hsub : S.μ.real {x | τ < |S.Sn n x|} ≤ S.μ.real {x | τ ^ 2 ≤ S.Sn n x ^ 2} := by
    refine measureReal_mono (fun x hx => ?_) (measure_ne_top _ _)
    simp only [mem_ofPred_eq] at hx ⊢
    rw [← sq_abs (S.Sn n x)]
    nlinarith [abs_nonneg (S.Sn n x)]
  rw [pow_one, mul_one, le_div_iff₀ (by positivity)]
  have h0 : 0 ≤ τ ^ 2 := by positivity
  nlinarith

/-- Steps 3–5: the induction step `A_s → A_{2s}`, by strong induction on `n`. -/
theorem tail_step (S : Standing M) {A : ℝ} (hA : HolderNormLE S.α S.f A) (hA1 : 1 ≤ A)
    {K R0 : ℕ} (hR0 : 1 ≤ R0) (hK : 128 * R0 ^ 4 ≤ K)
    (hcR : Real.exp 1 * S.L ^ 4 ≤ S.c * R0) {σ : ℕ} (hσ : 1 ≤ σ) {Bσ B2 : ℝ} (hBσ : 0 ≤ Bσ)
    (IH : ∀ m : ℕ, 1 ≤ m → ∀ τ : ℝ, 0 < τ →
      S.μ.real {x | τ < |S.Sn m x|} ≤ Bσ * m ^ σ / τ ^ (2 * σ))
    (h1 : (A * K) ^ (4 * σ) ≤ B2)
    (h2 : 2 * K ^ 2 * (Bσ ^ 2 * (32 * K) ^ (2 * σ) +
      25 * K ^ 2 * |S.C₀| * A ^ (4 * σ + 2) * (4 * K * σ) ^ (2 * σ)) ≤ B2) :
    ∀ n : ℕ, 1 ≤ n → ∀ τ : ℝ, 0 < τ →
      S.μ.real {x | τ < |S.Sn n x|} ≤ B2 * n ^ (2 * σ) / τ ^ (4 * σ) := by
  have hR4 : 1 ≤ R0 ^ 4 := Nat.one_le_pow _ _ hR0
  have hK128 : 128 ≤ K := le_trans (by omega) hK
  have hK1 : 1 ≤ K := by omega
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK1
  have hB2 : 0 ≤ B2 := le_trans (by positivity) h1
  have hL : 1 ≤ S.L := by linarith [S.two_le_L]
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IHn => ?_
  intro hn τ hτ
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hRHS : 0 ≤ B2 * n ^ (2 * σ) / τ ^ (4 * σ) := by positivity
  by_cases hτA : A * n ≤ τ
  · have : {x | τ < |S.Sn n x|} = ∅ := by
      ext x
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
      have := S.abs_Sn_le hA n x
      linarith [mul_comm A (n : ℝ)]
    rw [this, measureReal_empty]; exact hRHS
  push Not at hτA
  by_cases hnK : n < K
  · calc S.μ.real _ ≤ 1 := measureReal_le_one
      _ ≤ B2 * n ^ (2 * σ) / τ ^ (4 * σ) := by
        rw [le_div_iff₀ (by positivity), one_mul]
        have hnK' : (n : ℝ) ≤ K := by exact_mod_cast hnK.le
        have hnK2 : (n : ℝ) ^ (2 * σ) ≤ (K : ℝ) ^ (4 * σ) :=
          calc (n : ℝ) ^ (2 * σ) ≤ (K : ℝ) ^ (2 * σ) := pow_le_pow_left₀ (by positivity) hnK' _
            _ ≤ (K : ℝ) ^ (4 * σ) := pow_le_pow_right₀ hKr (by omega)
        calc τ ^ (4 * σ) ≤ (A * n) ^ (4 * σ) := pow_le_pow_left₀ hτ.le hτA.le _
          _ = A ^ (4 * σ) * n ^ (2 * σ) * n ^ (2 * σ) := by
              rw [mul_pow, show 4 * σ = 2 * σ + 2 * σ by ring, pow_add]; ring
          _ ≤ A ^ (4 * σ) * (K : ℝ) ^ (4 * σ) * n ^ (2 * σ) := by
              have : 0 ≤ A ^ (4 * σ) := by positivity
              have : 0 ≤ (n : ℝ) ^ (2 * σ) := by positivity
              nlinarith [mul_le_mul_of_nonneg_left hnK2 this]
          _ = (A * K) ^ (4 * σ) * n ^ (2 * σ) := by rw [mul_pow]
          _ ≤ B2 * n ^ (2 * σ) := by gcongr
  push Not at hnK
  -- the blocks
  have hKpos : 0 < K := by omega
  set ℓ := n / K with hℓ
  set r : ℕ → ℕ := fun j => j * n / K with hr
  have hℓ1 : 1 ≤ ℓ := Nat.div_pos hnK hKpos
  have hKℓ : K * ℓ ≤ n := Nat.mul_div_le n K
  have hnlt : n < K * ℓ + K := by
    have h1 : K * ℓ + n % K = n := Nat.div_add_mod n K
    have := Nat.mod_lt n hKpos; omega
  have hn2 : n ≤ 2 * K * ℓ := by
    have : K ≤ K * ℓ := Nat.le_mul_of_pos_right K hℓ1
    have : 2 * K * ℓ = K * ℓ + K * ℓ := by ring
    omega
  have hr0 : r 0 = 0 := by simp [hr]
  have hrK : r K = n := by simp only [hr]; exact Nat.mul_div_cancel_left n hKpos
  have hmono : Monotone r := fun a b h => Nat.div_le_div_right (Nat.mul_le_mul_right n h)
  set len : ℕ → ℕ := fun j => r (j + 1) - r j with hlen
  have hlen_lo : ∀ j, ℓ ≤ len j := fun j => by
    have := block_gap n K j (j + 1) (by omega); simpa using this
  have hlen_hi : ∀ j, len j ≤ ℓ + 1 := fun j => block_len_le n K j hKpos
  have hlen2 : ∀ j, len j ≤ 2 * ℓ := fun j => by have := hlen_hi j; omega
  have hlen1 : ∀ j, 1 ≤ len j := fun j => le_trans hℓ1 (hlen_lo j)
  have hKlenN : ∀ j, K * len j ≤ 2 * n := fun j =>
    calc K * len j ≤ K * (2 * ℓ) := Nat.mul_le_mul_left _ (hlen2 j)
      _ = 2 * (K * ℓ) := by ring
      _ ≤ 2 * n := by omega
  have hKlen : ∀ j, (K : ℝ) * len j ≤ 2 * n := fun j => by exact_mod_cast hKlenN j
  have hlen_lt : ∀ j, len j < n := fun j => by
    have h2 : 128 * len j ≤ K * len j := Nat.mul_le_mul_right _ hK128
    have := hKlenN j
    omega
  set Y : ℕ → M → ℝ := fun j x => S.Sn (len j) ((⇑S.T)^[r j] x) with hY
  have hdecomp : ∀ x, S.Sn n x = ∑ j ∈ Finset.range K, Y j x := by
    intro x
    have := birkhoffSum_blocks (⇑S.T) S.f r hr0 hmono K x
    rw [hrK] at this
    exact this
  set P := (Finset.range K ×ˢ Finset.range K).filter
    (fun p : ℕ × ℕ => p.1 < p.2 ∧ R0 ≤ p.2 - p.1) with hP
  have hincl : {x | τ < |S.Sn n x|} ⊆ (⋃ j ∈ Finset.range K, {x | τ / (2 * R0) < |Y j x|}) ∪
      ⋃ p ∈ P, {x | τ / (2 * K) < |Y p.1 x| ∧ τ / (2 * K) < |Y p.2 x|} := by
    intro x hx
    simp only [mem_ofPred_eq] at hx
    by_cases hp : ∃ p ∈ P, τ / (2 * K) < |Y p.1 x| ∧ τ / (2 * K) < |Y p.2 x|
    · right; obtain ⟨p, hpP, hp⟩ := hp; exact mem_iUnion₂.2 ⟨p, hpP, hp⟩
    · left
      push Not at hp
      obtain ⟨j, hj, hjx⟩ := dichotomy_real hK1 hR0 (fun j => Y j x) (T := τ)
        (by rw [← hdecomp]; exact hx) (by
          intro j j' hjj' hj' hR h
          have hmem : (j, j') ∈ P := by
            simp only [hP, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
          exact absurd (hp (j, j') hmem h.1) (not_le.2 h.2))
      exact mem_iUnion₂.2 ⟨j, Finset.mem_range.2 hj, hjx⟩
  have hsingle : ∀ j ∈ Finset.range K, S.μ.real {x | τ / (2 * R0) < |Y j x|} ≤
      B2 * n ^ (2 * σ) / τ ^ (4 * σ) / (2 * K) := by
    intro j _
    have hpre : S.μ.real {x | τ / (2 * R0) < |Y j x|} =
        S.μ.real {x | τ / (2 * R0) < |S.Sn (len j) x|} :=
      (S.inv.iterate (r j)).measureReal_preimage
        (S.measurableSet_lt_abs (S.Sn_cont _) _).nullMeasurableSet
    rw [hpre]
    have hR0r : (0 : ℝ) < R0 := by exact_mod_cast hR0
    calc _ ≤ B2 * (len j : ℝ) ^ (2 * σ) / (τ / (2 * R0)) ^ (4 * σ) :=
          IHn (len j) (hlen_lt j) (hlen1 j) _ (by positivity)
      _ ≤ _ := num_single hR0 hK hσ (Nat.cast_nonneg _) (hKlen j) hτ hB2
  have hpair : ∀ p ∈ P, S.μ.real {x | τ / (2 * K) < |Y p.1 x| ∧ τ / (2 * K) < |Y p.2 x|} ≤
      (Bσ ^ 2 * (32 * K) ^ (2 * σ) +
        25 * K ^ 2 * |S.C₀| * A ^ (4 * σ + 2) * (4 * K * σ) ^ (2 * σ)) *
        n ^ (2 * σ) / τ ^ (4 * σ) := by
    rintro ⟨j, j'⟩ hp
    simp only [hP, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    obtain ⟨⟨hj, hj'⟩, hjj', hR⟩ := hp
    set k := r j' - r j with hk
    have hgap : (j' - j) * ℓ ≤ k := block_gap n K j j' hjj'.le
    have hkR : R0 * ℓ ≤ k := le_trans (Nat.mul_le_mul_right _ hR) hgap
    have hk1 : 1 ≤ k := le_trans (Nat.one_le_iff_ne_zero.2 (by positivity)) hkR
    have hrj' : r j' = k + r j := by have := hmono hjj'.le; omega
    have hθ : 0 < τ / (2 * K) := by positivity
    have hset : {x | τ / (2 * K) < |Y (j, j').1 x| ∧ τ / (2 * K) < |Y (j, j').2 x|} =
        {x | τ / (2 * K) < |S.Sn (len j) ((⇑S.T)^[r j] x)| ∧
          τ / (2 * K) < |S.Sn (len j') ((⇑S.T)^[k + r j] x)|} := by
      simp only [hY, hrj']
    rw [hset]
    refine (S.pair_bound hA (hlen1 j) (hlen1 j') hk1 hθ).trans ?_
    have hm1 := IH (len j) (hlen1 j) _ (half_pos hθ)
    have hm2 := IH (len j') (hlen1 j') _ (half_pos hθ)
    have hp1 := num_pairmean (σ := σ) hK1 (Nat.cast_nonneg _) (hKlen j) hτ hBσ
    have hp2 := num_pairmean (σ := σ) hK1 (Nat.cast_nonneg _) (hKlen j') hτ hBσ
    have hmix := num_mix (C0 := S.C₀) S.c_pos hL hA1 hK1 hn hτ hτA hcR hkR (hlen2 j) (hlen2 j')
      hn2 hσ
    have hprod : S.μ.real {x | τ / (2 * K) / 2 < |S.Sn (len j) x|} *
        S.μ.real {x | τ / (2 * K) / 2 < |S.Sn (len j') x|} ≤
        Bσ ^ 2 * (32 * K) ^ (2 * σ) * n ^ (2 * σ) / τ ^ (4 * σ) := by
      calc _ ≤ (Bσ * (32 * K * n) ^ σ / τ ^ (2 * σ)) * (Bσ * (32 * K * n) ^ σ / τ ^ (2 * σ)) :=
            mul_le_mul (hm1.trans hp1) (hm2.trans hp2) measureReal_nonneg (by positivity)
        _ = _ := by
            rw [mul_pow (32 * (K : ℝ)) (n : ℝ), show 4 * σ = 2 * σ + 2 * σ by ring, pow_add]
            generalize (32 : ℝ) * K = W
            field_simp
            ring
    rw [add_mul, add_div]
    linarith
  have hcard : (P.card : ℝ) ≤ K ^ 2 := by
    have : P.card ≤ K * K := (Finset.card_filter_le _ _).trans (by simp [Finset.card_product])
    calc (P.card : ℝ) ≤ ((K * K : ℕ) : ℝ) := by exact_mod_cast this
      _ = K ^ 2 := by push_cast; ring
  set W : ℝ := (n : ℝ) ^ (2 * σ) / τ ^ (4 * σ) with hW
  have hW0 : 0 ≤ W := by positivity
  set Z : ℝ := Bσ ^ 2 * (32 * K) ^ (2 * σ) +
    25 * K ^ 2 * |S.C₀| * A ^ (4 * σ + 2) * (4 * K * σ) ^ (2 * σ) with hZ
  have hZ0 : 0 ≤ Z := by positivity
  have hpair' : ∀ p ∈ P, S.μ.real {x | τ / (2 * K) < |Y p.1 x| ∧ τ / (2 * K) < |Y p.2 x|} ≤
      Z * W := fun p hp => by rw [hW, ← mul_div_assoc]; exact hpair p hp
  have hsingle' : ∀ j ∈ Finset.range K, S.μ.real {x | τ / (2 * R0) < |Y j x|} ≤
      B2 * W / (2 * K) := fun j hj => by rw [hW, ← mul_div_assoc]; exact hsingle j hj
  calc S.μ.real {x | τ < |S.Sn n x|}
      ≤ S.μ.real ((⋃ j ∈ Finset.range K, {x | τ / (2 * R0) < |Y j x|}) ∪
          ⋃ p ∈ P, {x | τ / (2 * K) < |Y p.1 x| ∧ τ / (2 * K) < |Y p.2 x|}) :=
        measureReal_mono hincl
    _ ≤ S.μ.real (⋃ j ∈ Finset.range K, {x | τ / (2 * R0) < |Y j x|}) +
          S.μ.real (⋃ p ∈ P, {x | τ / (2 * K) < |Y p.1 x| ∧ τ / (2 * K) < |Y p.2 x|}) :=
        measureReal_union_le _ _
    _ ≤ (∑ j ∈ Finset.range K, S.μ.real {x | τ / (2 * R0) < |Y j x|}) +
          ∑ p ∈ P, S.μ.real {x | τ / (2 * K) < |Y p.1 x| ∧ τ / (2 * K) < |Y p.2 x|} :=
        add_le_add (measureReal_biUnion_finset_le _ _) (measureReal_biUnion_finset_le _ _)
    _ ≤ (Finset.range K).card • (B2 * W / (2 * K)) + P.card • (Z * W) :=
        add_le_add (Finset.sum_le_card_nsmul _ _ _ hsingle') (Finset.sum_le_card_nsmul _ _ _ hpair')
    _ = B2 * W / 2 + P.card * (Z * W) := by
        simp only [Finset.card_range, nsmul_eq_mul]; field_simp
    _ ≤ B2 * W / 2 + K ^ 2 * (Z * W) := by gcongr
    _ ≤ B2 * W := by
        have : 2 * K ^ 2 * Z * W ≤ B2 * W := by
          apply mul_le_mul_of_nonneg_right _ hW0; rw [hZ]; linarith
        nlinarith
    _ = B2 * n ^ (2 * σ) / τ ^ (4 * σ) := by rw [hW, mul_div_assoc]

end Standing

namespace Standing

/-- Steps 1–6 combined: polynomial tails of all dyadic orders, with explicit growth in the
order. -/
theorem exists_poly_tail (S : Standing M) : ∃ H : ℝ, 1 ≤ H ∧ ∃ ρ : ℕ, 1 ≤ ρ ∧
    ∀ k : ℕ, ∀ n : ℕ, 1 ≤ n → ∀ τ : ℝ, 0 < τ →
      S.μ.real {x | τ < |S.Sn n x|} ≤
        (H * ((2 ^ k : ℕ) : ℝ) ^ ρ * Real.sqrt n / τ) ^ (2 * 2 ^ k) := by
  obtain ⟨A0, hA0⟩ := S.f_holder
  set A := max 1 A0 with hAdef
  have hA : HolderNormLE S.α S.f A := hA0.mono' (le_max_right _ _)
  have hA1 : 1 ≤ A := le_max_left _ _
  set R0 : ℕ := ⌈Real.exp 1 * S.L ^ 4 / S.c⌉₊ + 1 with hR0def
  have hR0 : 1 ≤ R0 := by omega
  have hcR : Real.exp 1 * S.L ^ 4 ≤ S.c * R0 := by
    have h1 := Nat.le_ceil (Real.exp 1 * S.L ^ 4 / S.c)
    have h2 : (⌈Real.exp 1 * S.L ^ 4 / S.c⌉₊ : ℝ) ≤ R0 := by
      rw [hR0def]; push_cast; linarith
    rw [div_le_iff₀ S.c_pos] at h1
    nlinarith [S.c_pos]
  set K : ℕ := 128 * R0 ^ 4 with hKdef
  have hK1 : 1 ≤ K := by have := Nat.one_le_pow 4 R0 hR0; omega
  set ρ : ℕ := 32 * K with hρdef
  have hρ1 : 1 ≤ ρ := by omega
  have hρ : 32 * K ≤ 4 ^ ρ := (Nat.lt_pow_self (by norm_num)).le
  clear_value ρ K R0
  set V : ℝ := |S.corr 0| + 2 * ∑' i : ℕ, |S.corr (i + 1)| with hV
  set H : ℝ := 1 + 8 * K ^ 2 * |V| + (1600 * K ^ 6 * |S.C₀| * A ^ 2 + 1) * (16 * K ^ 2 * A ^ 4) +
      8 * K ^ 6 * A ^ 4 with hH
  obtain ⟨hbase, hstep⟩ := num_ansatz hK1 hρ1 hρ hA1 (abs_nonneg S.C₀) (V := V) le_rfl
  have hH1 : 1 ≤ H := by
    have : 0 ≤ 8 * (K : ℝ) ^ 2 * |V| := by positivity
    have : 0 ≤ (1600 * (K : ℝ) ^ 6 * |S.C₀| * A ^ 2 + 1) * (16 * K ^ 2 * A ^ 4) := by positivity
    have : 0 ≤ 8 * (K : ℝ) ^ 6 * A ^ 4 := by positivity
    linarith
  have hδ : 1 / (8 * (K : ℝ) ^ 2) ≤ 1 := by
    have : (1 : ℝ) ≤ K := by exact_mod_cast hK1
    rw [div_le_one (by positivity)]; nlinarith
  have hclaim : ∀ k : ℕ, ∀ n : ℕ, 1 ≤ n → ∀ τ : ℝ, 0 < τ →
      S.μ.real {x | τ < |S.Sn n x|} ≤ Bans K ρ H (2 ^ k) * n ^ (2 ^ k) / τ ^ (2 * 2 ^ k) := by
    intro k
    induction k with
    | zero =>
      intro n hn τ hτ
      refine (S.tail_base n hn τ hτ).trans ?_
      simp only [pow_zero]
      gcongr
    | succ k ih =>
      have hσ : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      obtain ⟨h1, h2⟩ := hstep (2 ^ k) hσ
      have := S.tail_step hA hA1 hR0 hKdef.ge hcR hσ (Bans_nonneg _ _ _ _) ih h1 h2
      intro n hn τ hτ
      have e1 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      have e2 : 2 * 2 ^ (k + 1) = 4 * 2 ^ k := by ring
      rw [e2, e1]
      exact this n hn τ hτ
  refine ⟨H, hH1, ρ, hρ1, fun k n hn τ hτ => (hclaim k n hn τ hτ).trans ?_⟩
  set σ : ℕ := 2 ^ k
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have e : (H * (σ : ℝ) ^ ρ * Real.sqrt n / τ) ^ (2 * σ) =
      (H ^ 2 * (σ : ℝ) ^ (2 * ρ)) ^ σ * n ^ σ / τ ^ (2 * σ) := by
    rw [pow_mul, div_pow, mul_pow, Real.sq_sqrt hn0, pow_mul τ, div_pow, mul_pow, mul_pow,
      ← pow_mul, mul_comm ρ 2]
  rw [e]
  unfold Bans
  gcongr
  calc 1 / (8 * (K : ℝ) ^ 2) * (H ^ 2 * (σ : ℝ) ^ (2 * ρ)) ^ σ
      ≤ 1 * (H ^ 2 * (σ : ℝ) ^ (2 * ρ)) ^ σ := by gcongr
    _ = _ := one_mul _


/-- Step 7, the stretched exponential tail (3.1). -/
theorem tail_exp (S : Standing M) {H : ℝ} (hH1 : 1 ≤ H) {ρn : ℕ} (hρ1 : 1 ≤ ρn)
    (htail : ∀ k : ℕ, ∀ n : ℕ, 1 ≤ n → ∀ τ : ℝ, 0 < τ → S.μ.real {x | τ < |S.Sn n x|} ≤
      (H * ((2 ^ k : ℕ) : ℝ) ^ ρn * Real.sqrt n / τ) ^ (2 * 2 ^ k)) :
    ∀ n : ℕ, 1 ≤ n → ∀ t : ℝ, 0 < t → S.μ.real {x | t * Real.sqrt n < |S.Sn n x|} ≤
      Real.exp 1 * Real.exp (-(1 / (Real.exp 1 * H) ^ (1 / (ρn : ℝ))) * t ^ (1 / (ρn : ℝ))) := by
  intro n hn t ht
  have hρ0 : (ρn : ℝ) ≠ 0 := by have : (1 : ℝ) ≤ ρn := by exact_mod_cast hρ1
                                linarith
  have heH : 0 < Real.exp 1 * H := by positivity
  set u : ℝ := (t / (Real.exp 1 * H)) ^ (1 / (ρn : ℝ)) with hu_def
  have hu : 1 / (Real.exp 1 * H) ^ (1 / (ρn : ℝ)) * t ^ (1 / (ρn : ℝ)) = u := by
    rw [hu_def, Real.div_rpow ht.le heH.le]; ring
  rw [neg_mul, hu]
  have hu0 : 0 ≤ u := by positivity
  by_cases hu1 : u < 1
  · calc S.μ.real _ ≤ 1 := measureReal_le_one
      _ ≤ Real.exp 1 * Real.exp (-u) := by
          rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
  push Not at hu1
  set k := Nat.log 2 ⌊u⌋₊ with hk
  have hfl : ⌊u⌋₊ ≠ 0 := by have := Nat.floor_pos.2 hu1; omega
  set σr : ℝ := ((2 ^ k : ℕ) : ℝ) with hσr
  have hσle : σr ≤ u :=
    (Nat.cast_le.2 (Nat.pow_log_le_self 2 hfl)).trans (Nat.floor_le hu0)
  have hσgt : u < 2 * σr := by
    have h1 := Nat.lt_floor_add_one u
    have h2 : ⌊u⌋₊ < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
    have h3 : ((⌊u⌋₊ : ℕ) : ℝ) + 1 ≤ ((2 ^ (k + 1) : ℕ) : ℝ) := by exact_mod_cast h2
    rw [hσr]; push_cast at h3 ⊢; rw [pow_succ] at h3; linarith
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have h := htail k n hn (t * Real.sqrt n) (by positivity)
  have e1 : H * σr ^ ρn * Real.sqrt n / (t * Real.sqrt n) = H * σr ^ ρn / t := by
    field_simp
  rw [← hσr, e1] at h
  have hσρ : σr ^ ρn ≤ t / (Real.exp 1 * H) :=
    calc σr ^ ρn ≤ u ^ ρn := pow_le_pow_left₀ (by positivity) hσle _
      _ = t / (Real.exp 1 * H) := by
          rw [hu_def, one_div]; exact Real.rpow_inv_natCast_pow (by positivity) (by omega)
  have hb : H * σr ^ ρn / t ≤ Real.exp (-1) := by
    rw [div_le_iff₀ ht]
    calc H * σr ^ ρn ≤ H * (t / (Real.exp 1 * H)) := by gcongr
      _ = Real.exp (-1) * t := by rw [Real.exp_neg]; field_simp
  calc S.μ.real _ ≤ (H * σr ^ ρn / t) ^ (2 * 2 ^ k) := h
    _ ≤ Real.exp (-1) ^ (2 * 2 ^ k) := pow_le_pow_left₀ (by positivity) hb _
    _ = Real.exp (-(2 * σr)) := by
        rw [← Real.exp_nat_mul, hσr]; push_cast; ring_nf
    _ ≤ Real.exp (-u) := Real.exp_le_exp.2 (by linarith)
    _ ≤ Real.exp 1 * Real.exp (-u) :=
        le_mul_of_one_le_left (Real.exp_pos _).le (Real.one_le_exp (by norm_num))

/-- Step 7, the moment bound (3.2). -/
theorem moment_bound (S : Standing M) {H : ℝ} (hH1 : 1 ≤ H) {ρn : ℕ}
    (htail : ∀ k : ℕ, ∀ n : ℕ, 1 ≤ n → ∀ τ : ℝ, 0 < τ → S.μ.real {x | τ < |S.Sn n x|} ≤
      (H * ((2 ^ k : ℕ) : ℝ) ^ ρn * Real.sqrt n / τ) ^ (2 * 2 ^ k)) :
    ∀ n : ℕ, 1 ≤ n → ∀ p : ℝ, 2 ≤ p →
      (∫ x, |S.Sn n x| ^ p ∂S.μ) ^ (1 / p) ≤ 2 * H * 2 ^ ρn * p ^ (ρn : ℝ) * Real.sqrt n := by
  intro n hn p hp
  have hp0 : 0 < p := by linarith
  set k := Nat.log 2 ⌊p⌋₊ + 1 with hk
  have hfl : ⌊p⌋₊ ≠ 0 := by have := Nat.floor_pos.2 (by linarith : (1 : ℝ) ≤ p); omega
  set σr : ℝ := ((2 ^ k : ℕ) : ℝ) with hσr
  have hσgt : p < σr := by
    have h1 := Nat.lt_floor_add_one p
    have h2 : ⌊p⌋₊ < 2 ^ k := Nat.lt_pow_succ_log_self (by norm_num) _
    have h3 : ((⌊p⌋₊ : ℕ) : ℝ) + 1 ≤ ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast h2
    linarith
  have hσle : σr ≤ 2 * p := by
    have h1 : 2 ^ Nat.log 2 ⌊p⌋₊ ≤ ⌊p⌋₊ := Nat.pow_log_le_self 2 hfl
    have h2 : ((2 ^ Nat.log 2 ⌊p⌋₊ : ℕ) : ℝ) ≤ p :=
      (Nat.cast_le.2 h1).trans (Nat.floor_le hp0.le)
    rw [hσr, hk, pow_succ]; push_cast at h2 ⊢; linarith
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  set Λ : ℝ := H * σr ^ ρn * Real.sqrt n with hΛ
  have hΛ0 : 0 < Λ := by positivity
  set q : ℝ := ((2 * 2 ^ k : ℕ) : ℝ) with hq
  have hq2 : q = 2 * σr := by rw [hq, hσr]; push_cast; ring
  have hmom := moment_le_of_tail (μ := S.μ) (Y := fun x => |S.Sn n x|)
    (S.Sn_cont n).abs.measurable (fun x => abs_nonneg _) hp0 (q := q) (by rw [hq2]; linarith) hΛ0
    (fun t ht => by
      rw [hq, Real.rpow_natCast]
      exact htail k n hn t (hΛ0.trans ht))
  have hI0 : 0 ≤ ∫ x, |S.Sn n x| ^ p ∂S.μ :=
    integral_nonneg fun x => Real.rpow_nonneg (abs_nonneg _) _
  have hqp : q / (q - p) ≤ 2 := by
    rw [div_le_iff₀ (by rw [hq2]; linarith)]; rw [hq2]; linarith
  have h2 : ∫ x, |S.Sn n x| ^ p ∂S.μ ≤ 2 * Λ ^ p :=
    hmom.trans (mul_le_mul_of_nonneg_right hqp (by positivity))
  calc (∫ x, |S.Sn n x| ^ p ∂S.μ) ^ (1 / p) ≤ (2 * Λ ^ p) ^ (1 / p) :=
        Real.rpow_le_rpow hI0 h2 (by positivity)
    _ = (2 : ℝ) ^ (1 / p) * Λ := by
        rw [Real.mul_rpow (by norm_num) (by positivity), one_div,
          Real.rpow_rpow_inv hΛ0.le hp0.ne']
    _ ≤ 2 * Λ := by
        gcongr
        calc (2 : ℝ) ^ (1 / p) ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by rw [div_le_one hp0]; linarith)
          _ = 2 := Real.rpow_one 2
    _ ≤ 2 * (H * (2 * p) ^ ρn * Real.sqrt n) := by
        rw [hΛ]; gcongr
    _ = 2 * H * 2 ^ ρn * p ^ (ρn : ℝ) * Real.sqrt n := by
        rw [Real.rpow_natCast, mul_pow]; ring


theorem maxS_nonneg (S : Standing M) (n : ℕ) (x : M) : 0 ≤ S.maxS n x :=
  Finset.le_sup'_of_le _ (Finset.mem_range.2 (Nat.succ_pos n)) (abs_nonneg _)

theorem maxS_measurable (S : Standing M) (n : ℕ) : Measurable (S.maxS n) :=
  Finset.measurable_range_sup'' fun k _ => (S.Sn_cont k).abs.measurable

/-- Step 6 of the proof of Lemma 3.2, using the maximal inequality in Theorem 3.1. -/
theorem max_bound (S : Standing M) {H : ℝ} (hH1 : 1 ≤ H) {ρn : ℕ}
    (htail : ∀ k : ℕ, ∀ n : ℕ, 1 ≤ n → ∀ τ : ℝ, 0 < τ → S.μ.real {x | τ < |S.Sn n x|} ≤
      (H * ((2 ^ k : ℕ) : ℝ) ^ ρn * Real.sqrt n / τ) ^ (2 * 2 ^ k)) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      (∫ x, S.maxS n x ^ 3 ∂S.μ) ^ ((1 : ℝ) / 3) ≤ C * Real.sqrt n := by
  obtain ⟨K0, hK0, hmax⟩ := Theorem_3_1
  set u : ℝ := (2 * H * 2 ^ ρn) ^ 2 with hu
  have hu0 : 0 ≤ u := by positivity
  set W : ℝ := K0 * u ^ 2 + 1 with hW
  have hW1 : 1 ≤ W := by have : 0 ≤ K0 * u ^ 2 := by positivity
                         linarith
  refine ⟨4 * W, by positivity, fun n hn => ?_⟩
  have hcond : ∀ t : ℝ, 0 < t → ∀ i j : ℕ, i ≤ j → j ≤ n →
      S.μ {ω | t ≤ |∑ l ∈ Finset.Ico i j, S.f ((⇑S.T)^[l] ω)|} ≤
        ENNReal.ofReal ((∑ l ∈ Finset.Ico i j, (fun _ => u) l) ^ 2 / t ^ 4) := by
    intro t ht i j hij hjn
    have hsum : ∀ ω, ∑ l ∈ Finset.Ico i j, S.f ((⇑S.T)^[l] ω) = S.Sn (j - i) ((⇑S.T)^[i] ω) := by
      intro ω
      rw [Finset.sum_Ico_eq_sum_range]
      show _ = ∑ l ∈ Finset.range (j - i), S.f ((⇑S.T)^[l] ((⇑S.T)^[i] ω))
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← Function.iterate_add_apply, add_comm]
    simp only [hsum, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    have hcl : MeasurableSet {ω | t ≤ |S.Sn (j - i) ω|} :=
      (isClosed_le continuous_const (S.Sn_cont _).abs).measurableSet
    have hpre : S.μ {ω | t ≤ |S.Sn (j - i) ((⇑S.T)^[i] ω)|} = S.μ {ω | t ≤ |S.Sn (j - i) ω|} :=
      (S.inv.iterate i).measure_preimage hcl.nullMeasurableSet
    rw [hpre]
    rcases Nat.eq_zero_or_pos (j - i) with h0 | hpos
    · have : {ω | t ≤ |S.Sn (j - i) ω|} = ∅ := by
        ext ω
        simp only [h0, Standing.Sn, birkhoffSum_zero_apply, abs_zero, mem_ofPred_eq,
          mem_empty_iff_false, iff_false, not_le]
        exact ht
      rw [this, measure_empty]; exact zero_le
    · set m := j - i
      have hsm : Real.sqrt m ^ 4 = (m : ℝ) ^ 2 := by
        rw [show 4 = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (Nat.cast_nonneg _)]
      have he : (H * ((2 ^ 1 : ℕ) : ℝ) ^ ρn * Real.sqrt m / (t / 2)) ^ (2 * 2 ^ 1) =
          ((m : ℝ) * u) ^ 2 / t ^ 4 := by
        rw [show 2 * 2 ^ 1 = 4 by norm_num, div_pow, mul_pow, hsm, hu]
        push_cast
        field_simp
      calc S.μ {ω | t ≤ |S.Sn m ω|} ≤ S.μ {ω | t / 2 < |S.Sn m ω|} :=
            measure_mono fun ω h => lt_of_lt_of_le (half_lt_self ht) h
        _ = ENNReal.ofReal (S.μ.real {ω | t / 2 < |S.Sn m ω|}) := by rw [ofReal_measureReal]
        _ ≤ _ := ENNReal.ofReal_le_ofReal ((htail 1 m hpos (t / 2) (by positivity)).trans he.le)
  have hM := hmax S.μ n (fun l ω => S.f ((⇑S.T)^[l] ω)) u
    (fun l => (S.f_cont.comp (S.iterate_cont l)).measurable) hu0 hcond
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  set Λ : ℝ := W * Real.sqrt n with hΛ
  have hΛ0 : 0 < Λ := by positivity
  have hΛ4 : K0 * ((n : ℝ) * u) ^ 2 ≤ Λ ^ 4 := by
    have hsn4 : Real.sqrt n ^ 4 = (n : ℝ) ^ 2 := by
      rw [show 4 = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (Nat.cast_nonneg _)]
    rw [hΛ, mul_pow W, hsn4]
    have : W ≤ W ^ 4 := le_self_pow₀ hW1 (by norm_num)
    have hn2 : 0 ≤ (n : ℝ) ^ 2 := by positivity
    nlinarith
  have htl : ∀ t : ℝ, Λ < t → S.μ.real {x | t < S.maxS n x} ≤ (Λ / t) ^ (4 : ℝ) := by
    intro t ht
    have ht0 : 0 < t := hΛ0.trans ht
    have h1 : S.μ.real {x | t < S.maxS n x} ≤ S.μ.real {x | t ≤ S.maxS n x} :=
      measureReal_mono fun x (hx : t < S.maxS n x) => (le_of_lt hx : t ≤ S.maxS n x)
    have h2 : S.μ.real {x | t ≤ S.maxS n x} ≤ K0 * ((n : ℝ) * u) ^ 2 / t ^ 4 := by
      have := hM t ht0
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
      exact ENNReal.toReal_le_of_le_ofReal (by positivity) this
    refine h1.trans (h2.trans ?_)
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, div_pow]
    gcongr
  have hmom := moment_le_of_tail (μ := S.μ) (S.maxS_measurable n) (S.maxS_nonneg n)
    (p := 3) (q := 4) (by norm_num) (by norm_num) hΛ0 htl
  have e : ∫ x, S.maxS n x ^ 3 ∂S.μ = ∫ x, S.maxS n x ^ (3 : ℝ) ∂S.μ := by
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [e]
  have hI0 : 0 ≤ ∫ x, S.maxS n x ^ (3 : ℝ) ∂S.μ :=
    integral_nonneg fun x => Real.rpow_nonneg (S.maxS_nonneg n x) _
  calc (∫ x, S.maxS n x ^ (3 : ℝ) ∂S.μ) ^ ((1 : ℝ) / 3)
      ≤ (4 / (4 - 3) * Λ ^ (3 : ℝ)) ^ ((1 : ℝ) / 3) :=
        Real.rpow_le_rpow hI0 hmom (by norm_num)
    _ = (4 : ℝ) ^ ((1 : ℝ) / 3) * Λ := by
        rw [show (4 : ℝ) / (4 - 3) = 4 by norm_num, Real.mul_rpow (by norm_num) (by positivity),
          one_div, Real.rpow_rpow_inv hΛ0.le (by norm_num)]
    _ ≤ 4 * Λ := by
        gcongr
        calc (4 : ℝ) ^ ((1 : ℝ) / 3) ≤ (4 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 4 := Real.rpow_one 4
    _ = 4 * W * Real.sqrt n := by rw [hΛ]; ring

/-- Normalised moments of every positive order are bounded uniformly in `n`. -/
theorem norm_moment (S : Standing M) {H : ℝ} (hH1 : 1 ≤ H) {ρn : ℕ}
    (htail : ∀ k : ℕ, ∀ n : ℕ, 1 ≤ n → ∀ τ : ℝ, 0 < τ → S.μ.real {x | τ < |S.Sn n x|} ≤
      (H * ((2 ^ k : ℕ) : ℝ) ^ ρn * Real.sqrt n / τ) ^ (2 * 2 ^ k)) (p : ℝ) (hp : 0 < p) :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ∫ x, |S.Sn n x / Real.sqrt n| ^ p ∂S.μ ≤ C := by
  set k := ⌈p⌉₊ with hk
  set σr : ℝ := ((2 ^ k : ℕ) : ℝ) with hσr
  have hσgt : p < σr := by
    have h1 : k < 2 ^ k := Nat.lt_two_pow_self
    have h2 : ((k : ℕ) : ℝ) < ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast h1
    exact (Nat.le_ceil p).trans_lt h2
  set Λ : ℝ := H * σr ^ ρn with hΛ
  have hΛ0 : 0 < Λ := by positivity
  set q : ℝ := ((2 * 2 ^ k : ℕ) : ℝ) with hq
  have hq2 : q = 2 * σr := by rw [hq, hσr]; push_cast; ring
  refine ⟨q / (q - p) * Λ ^ p, fun n hn => ?_⟩
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  refine moment_le_of_tail (μ := S.μ) (Y := fun x => |S.Sn n x / Real.sqrt n|)
    ((S.Sn_cont n).div_const _).abs.measurable (fun x => abs_nonneg _) hp
    (by rw [hq2]; linarith) hΛ0 (fun t ht => ?_)
  have ht0 : 0 < t := hΛ0.trans ht
  have hset : {x | t < |S.Sn n x / Real.sqrt n|} = {x | t * Real.sqrt n < |S.Sn n x|} := by
    ext x
    simp only [mem_ofPred_eq, abs_div, abs_of_pos hsn, lt_div_iff₀ hsn]
  rw [hset, hq, Real.rpow_natCast]
  refine (htail k n hn (t * Real.sqrt n) (by positivity)).trans (le_of_eq ?_)
  congr 1
  rw [hΛ, hσr]
  field_simp

end Standing

/-- **Lemma 3.2**: the moment bound and the maximal inequality, with the uniform tail estimates used in the proof.
The `L^p` norms are written with integrals. -/
theorem Lemma_3_2 (S : Standing M) :
    ∃ Cs cs ρ : ℝ, 0 < Cs ∧ 0 < cs ∧ 1 ≤ ρ ∧
      (∀ n : ℕ, 1 ≤ n → ∀ t : ℝ, 0 < t →
        (S.μ {x | t * Real.sqrt n < |S.Sn n x|}).toReal ≤ Cs * Real.exp (-cs * t ^ (1 / ρ))) ∧
      (∀ n : ℕ, 1 ≤ n → ∀ p : ℝ, 2 ≤ p →
        (∫ x, |S.Sn n x| ^ p ∂S.μ) ^ (1 / p) ≤ Cs * p ^ ρ * Real.sqrt n) ∧
      (∀ n : ℕ, 1 ≤ n → (∫ x, S.maxS n x ^ 3 ∂S.μ) ^ ((1 : ℝ) / 3) ≤ Cs * Real.sqrt n) := by
  obtain ⟨H, hH1, ρn, hρ1, htail⟩ := S.exists_poly_tail
  obtain ⟨C3, hC3pos, hC3⟩ := S.max_bound hH1 htail
  set Cs : ℝ := max (Real.exp 1) (max (2 * H * 2 ^ ρn) C3) with hCs
  have hCs1 : Real.exp 1 ≤ Cs := le_max_left _ _
  have hCs2 : 2 * H * 2 ^ ρn ≤ Cs := (le_max_left _ _).trans (le_max_right _ _)
  have hCs3 : C3 ≤ Cs := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨Cs, 1 / (Real.exp 1 * H) ^ (1 / (ρn : ℝ)), ρn, (Real.exp_pos 1).trans_le hCs1,
    by positivity, by exact_mod_cast hρ1, fun n hn t ht => ?_, fun n hn p hp => ?_,
    fun n hn => ?_⟩
  · refine (S.tail_exp hH1 hρ1 htail n hn t ht).trans ?_
    exact mul_le_mul_of_nonneg_right hCs1 (Real.exp_pos _).le
  · refine (S.moment_bound hH1 htail n hn p hp).trans ?_
    have : 0 ≤ p ^ (ρn : ℝ) * Real.sqrt n := by positivity
    calc 2 * H * 2 ^ ρn * p ^ (ρn : ℝ) * Real.sqrt n
        = 2 * H * 2 ^ ρn * (p ^ (ρn : ℝ) * Real.sqrt n) := by ring
      _ ≤ Cs * (p ^ (ρn : ℝ) * Real.sqrt n) := mul_le_mul_of_nonneg_right hCs2 this
      _ = _ := by ring
  · exact (hC3 n hn).trans (mul_le_mul_of_nonneg_right hCs3 (Real.sqrt_nonneg _))

/-- **Corollary 3.3**. -/
theorem Corollary_3_3 (S : Standing M) :
    (∀ p : ℝ, 1 ≤ p → ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      ∫ x, |S.Sn n x / Real.sqrt n| ^ p ∂S.μ ≤ C) ∧
    (∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ n : ℕ, 1 ≤ n →
      ∫ x in {x | R * Real.sqrt n < |S.Sn n x|}, S.Sn n x ^ 2 / n ∂S.μ ≤ ε) ∧
    (∃ M₄ : ℝ, ∀ n : ℕ, 1 ≤ n → ∫ x, (S.Sn n x / Real.sqrt n) ^ 4 ∂S.μ ≤ M₄) := by
  obtain ⟨H, hH1, ρn, hρ1, htail⟩ := S.exists_poly_tail
  have h4 : ∃ M₄ : ℝ, ∀ n : ℕ, 1 ≤ n → ∫ x, (S.Sn n x / Real.sqrt n) ^ 4 ∂S.μ ≤ M₄ := by
    obtain ⟨C, hC⟩ := S.norm_moment hH1 htail 4 (by norm_num)
    refine ⟨C, fun n hn => (le_of_eq ?_).trans (hC n hn)⟩
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, pow_abs,
      abs_of_nonneg (by positivity)]
  refine ⟨fun p hp => S.norm_moment hH1 htail p (by linarith), fun ε hε => ?_, h4⟩
  obtain ⟨M₄, hM₄⟩ := h4
  set R : ℝ := max M₄ 0 / ε + 1 with hR
  have hR1 : 1 ≤ R := by have : 0 ≤ max M₄ 0 / ε := by positivity
                         linarith
  refine ⟨R, fun n hn => ?_⟩
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hsq : Real.sqrt n ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg _)
  have hcont4 : Continuous fun x => (S.Sn n x / Real.sqrt n) ^ 4 / R ^ 2 :=
    (((S.Sn_cont n).div_const _).pow 4).div_const _
  have hcont2 : Continuous fun x => S.Sn n x ^ 2 / (n : ℝ) :=
    ((S.Sn_cont n).pow 2).div_const _
  have hmeas : MeasurableSet {x | R * Real.sqrt n < |S.Sn n x|} :=
    S.measurableSet_lt_abs (S.Sn_cont n) _
  calc ∫ x in {x | R * Real.sqrt n < |S.Sn n x|}, S.Sn n x ^ 2 / n ∂S.μ
      ≤ ∫ x in {x | R * Real.sqrt n < |S.Sn n x|}, (S.Sn n x / Real.sqrt n) ^ 4 / R ^ 2 ∂S.μ := by
        refine setIntegral_mono_on (S.integrable_of_cont hcont2).integrableOn
          (S.integrable_of_cont hcont4).integrableOn hmeas fun x hx => ?_
        simp only [mem_ofPred_eq] at hx
        set y := S.Sn n x / Real.sqrt n with hy
        have hyR : R < |y| := by rw [hy, abs_div, abs_of_pos hsn, lt_div_iff₀ hsn]; exact hx
        have hy2 : S.Sn n x ^ 2 / n = y ^ 2 := by rw [hy, div_pow, hsq]
        rw [hy2, le_div_iff₀ (by positivity)]
        have : R ^ 2 ≤ y ^ 2 := by
          rw [← sq_abs y]; exact pow_le_pow_left₀ (by linarith) hyR.le 2
        nlinarith [sq_nonneg y]
    _ ≤ ∫ x, (S.Sn n x / Real.sqrt n) ^ 4 / R ^ 2 ∂S.μ :=
        setIntegral_le_integral (S.integrable_of_cont hcont4) (ae_of_all _ fun x => by positivity)
    _ = (∫ x, (S.Sn n x / Real.sqrt n) ^ 4 ∂S.μ) / R ^ 2 := integral_div _ _
    _ ≤ max M₄ 0 / R ^ 2 := by gcongr; exact (hM₄ n hn).trans (le_max_left _ _)
    _ ≤ ε := by
        rw [div_le_iff₀ (by positivity)]
        have h1 : max M₄ 0 / ε < R := by rw [hR]; linarith
        rw [div_lt_iff₀ hε] at h1
        have : R ≤ R ^ 2 := le_self_pow₀ hR1 (by norm_num)
        nlinarith

end RenormalisationCLT
