import RenormalisationCLT.Section6Fixed
import RenormalisationCLT.Section6Fourier
import RenormalisationCLT.Section2EM
import RenormalisationCLT.CitedProofs.Brownian

/-!
# Sections 4.5 and 4.6: identification of the limit, proof of the forward implication of Theorem C

Lemma 4.11, Lemma 4.12 and the proof of items (i) and (ii) of Theorem A.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

noncomputable section

namespace RenormalisationCLT

variable {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-! ### Evaluation of paths -/

theorem ident_continuous_ev_const (t : ℝ) : Continuous (fun w : PathSpace => ev w t) :=
  continuous_eval_const _

theorem ident_ev_of_mem (w : PathSpace) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    ev w t = w ⟨t, h0, h1⟩ := by
  simp [ev, Set.projIcc_of_mem _ ⟨h0, h1⟩]

theorem ident_ev_of_le_zero (w : PathSpace) {t : ℝ} (h : t ≤ 0) : ev w t = w 0 := by
  rw [ev, Set.projIcc_of_le_left _ h]; rfl

theorem ident_ev_of_one_le (w : PathSpace) {t : ℝ} (h : 1 ≤ t) : ev w t = w 1 := by
  rw [ev, Set.projIcc_of_right_le _ h]; rfl

theorem ident_ev_zero' (w : PathSpace) : ev w 0 = w 0 := ident_ev_of_le_zero w le_rfl

theorem ident_ev_one' (w : PathSpace) : ev w 1 = w 1 := ident_ev_of_one_le w le_rfl

theorem ident_ev_concat (p : PathSpace × PathSpace) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    ev (concat p) t = (ev p.1 (2 * t) + ev p.2 (2 * t - 1) - p.2 0) / Real.sqrt 2 := by
  rw [ident_ev_of_mem _ h0 h1]; rfl

theorem ident_continuous_dyadicIncrements (r : ℕ) : Continuous (dyadicIncrements r) :=
  continuous_pi fun _ => (ident_continuous_ev_const _).sub (ident_continuous_ev_const _)

theorem ident_measurable_dyadicIncrements (r : ℕ) : Measurable (dyadicIncrements r) :=
  (ident_continuous_dyadicIncrements r).measurable

theorem ident_continuous_evalFinset (J : Finset ℝ≥0) : Continuous (evalFinset J) :=
  continuous_pi fun _ => ident_continuous_ev_const _

theorem ident_measurable_evalFinset (J : Finset ℝ≥0) : Measurable (evalFinset J) :=
  (ident_continuous_evalFinset J).measurable

theorem ident_continuous_eval_one : Continuous (fun w : PathSpace => w 1) :=
  continuous_eval_const _

/-! ### Dyadic increments of a concatenation -/

/-- The first half of `Fin (2^(r+1))`. -/
def ident_finL (r : ℕ) (j : Fin (2 ^ r)) : Fin (2 ^ (r + 1)) :=
  ⟨j, by have := j.2; rw [pow_succ]; omega⟩

/-- The second half of `Fin (2^(r+1))`. -/
def ident_finR (r : ℕ) (j : Fin (2 ^ r)) : Fin (2 ^ (r + 1)) :=
  ⟨2 ^ r + j, by have := j.2; rw [pow_succ]; omega⟩

theorem ident_fin_cases_LR (r : ℕ) (i : Fin (2 ^ (r + 1))) :
    (∃ j, i = ident_finL r j) ∨ ∃ j, i = ident_finR r j := by
  have hi : (i : ℕ) < 2 ^ r * 2 := i.2.trans_eq (pow_succ 2 r)
  by_cases h : (i : ℕ) < 2 ^ r
  · exact Or.inl ⟨⟨i, h⟩, Fin.ext rfl⟩
  · refine Or.inr ⟨⟨i - 2 ^ r, by omega⟩, Fin.ext ?_⟩
    simp only [ident_finR]; omega

theorem ident_prod_fin_LR {N : Type*} [CommMonoid N] (r : ℕ) (f : Fin (2 ^ (r + 1)) → N) :
    ∏ i, f i = (∏ j, f (ident_finL r j)) * ∏ j, f (ident_finR r j) := by
  have h : 2 ^ r + 2 ^ r = 2 ^ (r + 1) := by rw [pow_succ]; ring
  rw [← Fin.prod_congr' f h, Fin.prod_univ_add]
  rfl

theorem ident_two_pow_succ_real (r : ℕ) : (2 : ℝ) ^ (r + 1) = 2 * 2 ^ r := by ring

theorem ident_dyadicIncrements_concat_finL (r : ℕ) (p : PathSpace × PathSpace) (j : Fin (2 ^ r)) :
    dyadicIncrements (r + 1) (concat p) (ident_finL r j) = dyadicIncrements r p.1 j / Real.sqrt 2 := by
  have hj : (j : ℝ) + 1 ≤ 2 ^ r := by
    have := j.2; exact_mod_cast this
  have hpos : (0 : ℝ) < 2 ^ r := by positivity
  simp only [dyadicIncrements, ident_finL]
  rw [ident_ev_concat _ (by positivity) _, ident_ev_concat _ (by positivity) _]
  · rw [ident_ev_of_le_zero p.2, ident_ev_of_le_zero p.2]
    · rw [ident_two_pow_succ_real]
      have e1 : 2 * (((j : ℕ) : ℝ) / (2 * 2 ^ r)) = (j : ℝ) / 2 ^ r := by field_simp
      have e2 : 2 * ((((j : ℕ) : ℝ) + 1) / (2 * 2 ^ r)) = ((j : ℝ) + 1) / 2 ^ r := by field_simp
      rw [e1, e2]; ring
    · rw [ident_two_pow_succ_real, sub_nonpos, ← le_div_iff₀' (by norm_num), div_le_iff₀ (by positivity)]
      have : (0 : ℝ) ≤ j := by positivity
      linarith
    · rw [ident_two_pow_succ_real, sub_nonpos, ← le_div_iff₀' (by norm_num), div_le_iff₀ (by positivity)]
      linarith
  · rw [ident_two_pow_succ_real, div_le_iff₀ (by positivity)]; linarith
  · rw [ident_two_pow_succ_real, div_le_iff₀ (by positivity)]; linarith

theorem ident_dyadicIncrements_concat_finR (r : ℕ) (p : PathSpace × PathSpace) (j : Fin (2 ^ r)) :
    dyadicIncrements (r + 1) (concat p) (ident_finR r j) = dyadicIncrements r p.2 j / Real.sqrt 2 := by
  have hj : (j : ℝ) + 1 ≤ 2 ^ r := by
    have := j.2; exact_mod_cast this
  have hj0 : (0 : ℝ) ≤ j := by positivity
  have hpos : (0 : ℝ) < 2 ^ r := by positivity
  simp only [dyadicIncrements, ident_finR]
  push_cast
  rw [ident_ev_concat _ (by positivity) _, ident_ev_concat _ (by positivity) _]
  · rw [ident_ev_of_one_le p.1, ident_ev_of_one_le p.1]
    · rw [ident_two_pow_succ_real]
      have e1 : 2 * ((2 ^ r + (j : ℝ)) / (2 * 2 ^ r)) - 1 = (j : ℝ) / 2 ^ r := by
        field_simp; ring
      have e2 : 2 * ((2 ^ r + (j : ℝ) + 1) / (2 * 2 ^ r)) - 1 = ((j : ℝ) + 1) / 2 ^ r := by
        field_simp; ring
      rw [e1, e2]; ring
    · rw [ident_two_pow_succ_real, ← div_le_iff₀' (by norm_num), le_div_iff₀ (by positivity)]
      linarith
    · rw [ident_two_pow_succ_real, ← div_le_iff₀' (by norm_num), le_div_iff₀ (by positivity)]
      linarith
  · rw [ident_two_pow_succ_real, div_le_iff₀ (by positivity)]; linarith
  · rw [ident_two_pow_succ_real, div_le_iff₀ (by positivity)]; linarith

/-! ### Lemma 4.12 -/

theorem ident_map_div_sqrt_succ (μ : Measure ℝ) (r : ℕ) {B : Set ℝ} (hB : MeasurableSet B) :
    (μ.map (fun x => x / Real.sqrt (2 ^ (r + 1)))) B =
      (μ.map (fun x => x / Real.sqrt (2 ^ r))) ((fun x => x / Real.sqrt 2) ⁻¹' B) := by
  rw [Measure.map_apply (by fun_prop) hB, Measure.map_apply (by fun_prop)
    (measurableSet_preimage (by fun_prop) hB)]
  congr 1
  ext x
  simp only [Set.mem_preimage]
  rw [pow_succ, Real.sqrt_mul (by positivity), div_div]


/-! ### Lemma 4.11 -/

theorem ident_abs_pow_three_le_one_add_pow_four (x : ℝ) : |x| ^ 3 ≤ 1 + x ^ 4 := by
  have ha := abs_nonneg x
  have h4 : x ^ 4 = |x| ^ 4 := by rw [Even.pow_abs (by decide)]
  rw [h4]
  rcases le_total |x| 1 with h | h
  · nlinarith [pow_le_one₀ ha h (n := 3), pow_nonneg ha 4]
  · nlinarith [mul_le_mul_of_nonneg_left h (pow_nonneg ha 3)]

theorem Standing.ident_endpoint_eq (S : Standing M) (n : ℕ) :
    (fun x => S.Sn n x / Real.sqrt n) = (fun w : PathSpace => w 1) ∘ S.W n := by
  funext x; simp [Standing.W, Standing.Sn, polygonal_one]

theorem Standing.ident_continuous_endpoint (S : Standing M) (n : ℕ) :
    Continuous (fun x => S.Sn n x / Real.sqrt n) := by
  rw [S.ident_endpoint_eq n]; exact ident_continuous_eval_one.comp (S.continuous_W n)

theorem Standing.ident_map_P_endpoint (S : Standing M) (n : ℕ) :
    (S.P n).map (fun w : PathSpace => w 1) = law S.μ (fun x => S.Sn n x / Real.sqrt n) := by
  apply ProbabilityMeasure.toMeasure_injective
  change (S.μ.map (S.W n)).map (fun w : PathSpace => w 1) = S.μ.map _
  rw [Measure.map_map ident_continuous_eval_one.measurable (S.measurable_W n), S.ident_endpoint_eq n]

theorem Standing.ident_integral_Sn (S : Standing M) (n : ℕ) : ∫ x, S.Sn n x ∂S.μ = 0 := by
  simp only [Standing.Sn, birkhoffSum]
  have hint : ∀ i ∈ Finset.range n, Integrable (fun x => S.f ((⇑S.T)^[i] x)) S.μ :=
    fun i _ => (S.continuous_f.comp (S.T.continuous.iterate i)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_finsetSum _ hint]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hmp := S.inv.iterate i
  calc ∫ x, S.f ((⇑S.T)^[i] x) ∂S.μ = ∫ x, S.f x ∂(S.μ.map ((⇑S.T)^[i])) :=
        (integral_map hmp.measurable.aemeasurable S.continuous_f.aestronglyMeasurable).symm
    _ = 0 := by rw [hmp.map_eq]; exact S.f_centred

/-- The moment part of Lemma 4.11, for one limit `Q` of a sequence `ℙ_{N_l}`. -/
theorem Standing.ident_endpoint_limit (S : Standing M) (N : ℕ → ℕ)
    (hN : Tendsto N atTop atTop) (Q : ProbabilityMeasure PathSpace)
    (hconv : Tendsto (fun l => S.P (N l)) atTop (𝓝 Q)) (M₄ : ℝ)
    (hM₄ : ∀ n : ℕ, 1 ≤ n → ∫ x, (S.Sn n x / Real.sqrt n) ^ 4 ∂S.μ ≤ M₄) :
    (Q : Measure PathSpace).map (fun w => w 1) ∈ Mset S.sigmaSq ∧
      Integrable (fun x : ℝ => x ^ 4) ((Q : Measure PathSpace).map (fun w => w 1)) ∧
      ∫ x, x ^ 4 ∂((Q : Measure PathSpace).map (fun w => w 1)) ≤ M₄ := by
  set ν' : ProbabilityMeasure ℝ := Q.map (fun w => w 1)
  have hν'm : (ν' : Measure ℝ) = (Q : Measure PathSpace).map (fun w => w 1) := rfl
  rw [← hν'm]
  have hlim : Tendsto (fun l => law S.μ (fun x => S.Sn (N l) x / Real.sqrt (N l))) atTop
      (𝓝 ν') := by
    have := ((ProbabilityMeasure.continuous_map ident_continuous_eval_one).tendsto Q).comp hconv
    refine this.congr fun l => ?_
    exact S.ident_map_P_endpoint (N l)
  obtain ⟨L, hL⟩ := eventually_atTop.mp (hN.eventually_ge_atTop 1)
  set Nn : ℕ → ℕ := fun l => N (l + L)
  have hNn1 : ∀ l, 1 ≤ Nn l := fun l => hL _ (by omega)
  have hNn : Tendsto Nn atTop atTop := hN.comp (tendsto_add_atTop_nat L)
  set νs : ℕ → ProbabilityMeasure ℝ :=
    fun l => law S.μ (fun x => S.Sn (Nn l) x / Real.sqrt (Nn l))
  have hlim' : Tendsto νs atTop (𝓝 ν') := hlim.comp (tendsto_add_atTop_nat L)
  have hint_law : ∀ (n : ℕ) (g : ℝ → ℝ), Continuous g →
      ∫ x, g x ∂(law S.μ (fun x => S.Sn n x / Real.sqrt n) : Measure ℝ) =
        ∫ x, g (S.Sn n x / Real.sqrt n) ∂S.μ := by
    intro n g hg
    rw [law_val, integral_map (S.ident_continuous_endpoint n).measurable.aemeasurable
      hg.aestronglyMeasurable]
  have hintg : ∀ (n : ℕ) (g : ℝ → ℝ), Continuous g →
      Integrable g (law S.μ (fun x => S.Sn n x / Real.sqrt n) : Measure ℝ) := by
    intro n g hg
    rw [law_val, integrable_map_measure hg.aestronglyMeasurable
      (S.ident_continuous_endpoint n).measurable.aemeasurable]
    exact (hg.comp (S.ident_continuous_endpoint n)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h4 : ∀ l, ∫ x, x ^ 4 ∂(νs l : Measure ℝ) ≤ M₄ := fun l => by
    simp only [νs]
    rw [hint_law _ _ (by fun_prop)]; exact hM₄ _ (hNn1 l)
  obtain ⟨hm1, hm2⟩ := Billingsley_Theorem_3_5 hlim' M₄ (fun l => hintg _ _ (by fun_prop)) h4
  have e1 : ∀ l, ∫ x, x ∂(νs l : Measure ℝ) = 0 := by
    intro l
    simp only [νs]
    rw [hint_law _ (fun x => x) continuous_id, integral_div, S.ident_integral_Sn, zero_div]
  have e2 : ∀ l, ∫ x, x ^ 2 ∂(νs l : Measure ℝ) = (∫ x, S.Sn (Nn l) x ^ 2 ∂S.μ) / Nn l := by
    intro l
    simp only [νs]
    rw [hint_law _ _ (by fun_prop)]
    simp_rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    rw [integral_div]
  have hmean : ∫ x, x ∂(ν' : Measure ℝ) = 0 := by
    refine tendsto_nhds_unique hm1 ?_
    simp_rw [e1]; exact tendsto_const_nhds
  have hvar : ∫ x, x ^ 2 ∂(ν' : Measure ℝ) = S.sigmaSq := by
    refine tendsto_nhds_unique hm2 ?_
    simp_rw [e2]
    exact (Lemma_2_6 S).2.2.2.2.comp hNn
  have hlow := Billingsley_Theorem_3_4 hlim' 4 (by norm_num)
  have hrpow : ∀ x : ℝ, |x| ^ (4 : ℝ) = x ^ 4 := by
    intro x
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Even.pow_abs (by decide)]
  simp_rw [hrpow] at hlow
  have hM0 : 0 ≤ M₄ := (integral_nonneg (fun x => by positivity)).trans (h4 0)
  have hle : ∀ l, ∫⁻ x, ENNReal.ofReal (x ^ 4) ∂(νs l : Measure ℝ) ≤ ENNReal.ofReal M₄ := by
    intro l
    rw [← ofReal_integral_eq_lintegral_ofReal (hintg _ _ (by fun_prop))
      (Eventually.of_forall fun x => by positivity)]
    exact ENNReal.ofReal_le_ofReal (h4 l)
  have hlin : ∫⁻ x, ENNReal.ofReal (x ^ 4) ∂(ν' : Measure ℝ) ≤ ENNReal.ofReal M₄ :=
    hlow.trans (liminf_le_of_frequently_le' (Frequently.of_forall hle))
  have hint4 : Integrable (fun x : ℝ => x ^ 4) (ν' : Measure ℝ) := by
    refine (lintegral_ofReal_ne_top_iff_integrable (by fun_prop)
      (Eventually.of_forall fun x => by positivity)).mp ?_
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hlin
  have h4' : ∫ x, x ^ 4 ∂(ν' : Measure ℝ) ≤ M₄ := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => by positivity)
      (by fun_prop)]
    exact ENNReal.toReal_le_of_le_ofReal hM0 hlin
  refine ⟨⟨inferInstance, ?_, hmean, hvar⟩, hint4, h4'⟩
  refine Integrable.mono' ((integrable_const (1 : ℝ)).add hint4) (by fun_prop)
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_pow, abs_abs]
  exact ident_abs_pow_three_le_one_add_pow_four x

theorem ident_measurable_renorm_fun :
    Measurable (fun p : ℝ × ℝ => (p.1 + p.2) / Real.sqrt 2) := by fun_prop

theorem ident_d3_nonneg (ν ν' : Measure ℝ) : 0 ≤ d3 ν ν' :=
  Real.iSup_nonneg fun _ => by positivity

theorem ident_concat_apply_one_eq (p : PathSpace × PathSpace) :
    concat p 1 = (p.1 1 + p.2 1 - p.2 0) / Real.sqrt 2 := by
  have h := ident_ev_concat p (t := 1) zero_le_one le_rfl
  rw [ident_ev_one', ident_ev_of_one_le _ (by norm_num), ident_ev_of_one_le _ (by norm_num)] at h
  exact h

/-- The renormalisation step of Lemma 4.11: `(ev₁)_* Γ_*(P ⊗ P) = ℛ ((ev₁)_* P)`. -/
theorem ident_endpoint_renorm (P : Measure PathSpace) [IsProbabilityMeasure P]
    (h0 : ∀ᵐ w ∂P, w 0 = 0) :
    (renormPath P).map (fun w => w 1) = renorm (P.map (fun w => w 1)) := by
  have hev1 := ident_continuous_eval_one.measurable
  rw [renormPath, Measure.map_map hev1 continuous_concat.measurable, renorm,
    Measure.map_prod_map _ _ hev1 hev1,
    Measure.map_map ident_measurable_renorm_fun (hev1.prodMap hev1)]
  refine Measure.map_congr ?_
  have : ∀ᵐ p ∂(P.prod P), p.2 0 = 0 :=
    (measurePreserving_snd (μ := P) (ν := P)).quasiMeasurePreserving.ae h0
  filter_upwards [this] with p hp
  simp only [Function.comp_apply, Prod.map]
  rw [ident_concat_apply_one_eq, hp, sub_zero]

/-- The contraction argument of Lemma 4.11. -/
theorem ident_gaussian_of_chain {v K : ℝ} (hv : 0 ≤ v) (ν : ℕ → Measure ℝ)
    (hM : ∀ r, ν r ∈ Mset v) (hK : ∀ r, ∫ x, |x| ^ 3 ∂(ν r) ≤ K)
    (hrec : ∀ r, ν r = renorm (ν (r + 1))) (r : ℕ) : ν r = gaussianReal 0 v.toNNReal := by
  obtain ⟨hγ, hRγ⟩ := Lemma_4_9_d hv
  set γ : Measure ℝ := gaussianReal 0 v.toNNReal
  set C := (K + ∫ x, |x| ^ 3 ∂γ) / 6
  have hs : (1 : ℝ) < Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hbound : ∀ k r, d3 (ν r) γ ≤ C * (1 / Real.sqrt 2) ^ k := by
    intro k
    induction k with
    | zero =>
      intro r
      simp only [pow_zero, mul_one]
      refine (Lemma_4_9_a (hM r) hγ).2.trans ?_
      have := hK r
      simp only [C]; linarith
    | succ k ih =>
      intro r
      calc d3 (ν r) γ = d3 (renorm (ν (r + 1))) (renorm γ) := by rw [← hrec r, hRγ]
        _ ≤ d3 (ν (r + 1)) γ / Real.sqrt 2 := Lemma_4_9_b (hM _) hγ
        _ ≤ C * (1 / Real.sqrt 2) ^ k / Real.sqrt 2 := by gcongr; exact ih _
        _ = C * (1 / Real.sqrt 2) ^ (k + 1) := by ring
  have hlim : Tendsto (fun k : ℕ => C * (1 / Real.sqrt 2) ^ k) atTop (𝓝 0) := by
    have h1 : 1 / Real.sqrt 2 < 1 := by rw [div_lt_one (by positivity)]; exact hs
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) h1).const_mul C
  have : d3 (ν r) γ ≤ 0 := ge_of_tendsto' hlim (fun k => hbound k r)
  exact Lemma_4_9_c (hM r) hγ (le_antisymm this (ident_d3_nonneg _ _))

/-- **Lemma 4.11**.  The sequence `k = n ∘ φ` and the limits `Pr r` are those of
Proposition 4.6, and `ν r = (ev₁)_* Pr r`. -/
theorem Lemma_4_11 (S : Standing M) (k : ℕ → ℕ) (hk : Tendsto k atTop atTop)
    (Pr : ℕ → ProbabilityMeasure PathSpace)
    (hconv : ∀ r : ℕ, Tendsto (fun l => S.P (k l / 2 ^ r)) atTop (𝓝 (Pr r)))
    (hrec : ∀ r : ℕ, (Pr r : Measure PathSpace) = renormPath (Pr (r + 1) : Measure PathSpace))
    (h0 : ∀ r : ℕ, ∀ᵐ w ∂(Pr r : Measure PathSpace), w 0 = 0)
    (M₄ : ℝ) (hM₄ : ∀ n : ℕ, 1 ≤ n → ∫ x, (S.Sn n x / Real.sqrt n) ^ 4 ∂S.μ ≤ M₄) (r : ℕ) :
    let ν : ℕ → Measure ℝ := fun r => (Pr r : Measure PathSpace).map (fun w => w 1)
    ν r ∈ Mset S.sigmaSq ∧ ∫ x, x ^ 4 ∂(ν r) ≤ M₄ ∧ ν r = renorm (ν (r + 1)) ∧
      ν r = gaussianReal 0 S.sigmaSq.toNNReal := by
  intro ν
  have hmem : ∀ r, ν r ∈ Mset S.sigmaSq ∧ Integrable (fun x : ℝ => x ^ 4) (ν r) ∧
      ∫ x, x ^ 4 ∂(ν r) ≤ M₄ := fun r =>
    S.ident_endpoint_limit (fun l => k l / 2 ^ r)
      ((Nat.tendsto_div_const_atTop (by positivity)).comp hk) (Pr r) (hconv r) M₄ hM₄
  have hrecν : ∀ r, ν r = renorm (ν (r + 1)) := by
    intro r
    show (Pr r : Measure PathSpace).map (fun w => w 1) =
      renorm ((Pr (r + 1) : Measure PathSpace).map (fun w => w 1))
    rw [hrec r]
    exact ident_endpoint_renorm _ (h0 (r + 1))
  have hK : ∀ r, ∫ x, |x| ^ 3 ∂(ν r) ≤ 1 + M₄ := by
    intro r
    obtain ⟨hM, h4i, h4⟩ := hmem r
    have := hM.1
    calc ∫ x, |x| ^ 3 ∂(ν r) ≤ ∫ x, (1 + x ^ 4) ∂(ν r) :=
          integral_mono hM.2.1 ((integrable_const _).add h4i) ident_abs_pow_three_le_one_add_pow_four
      _ = 1 + ∫ x, x ^ 4 ∂(ν r) := by
          rw [integral_add (integrable_const _) h4i]; simp
      _ ≤ 1 + M₄ := by linarith
  exact ⟨(hmem r).1, (hmem r).2.2, hrecν r,
    ident_gaussian_of_chain (Lemma_2_6 S).2.1 ν (fun r => (hmem r).1) hK hrecν r⟩

/-- The level-zero increment is the endpoint for laws on paths starting at zero. -/
theorem ident_map_dyadicIncrements_zero (P : Measure PathSpace) [IsProbabilityMeasure P]
    (h0 : ∀ᵐ w ∂P, w 0 = 0) :
    P.map (dyadicIncrements 0) = Measure.pi (fun _ : Fin (2 ^ 0) => P.map (fun w => w 1)) := by
  refine (Measure.pi_eq fun s hs => ?_).symm
  have h1 : ∀ j : Fin (2 ^ 0), j = 0 := fun j => Fin.ext (by have := j.2; simp at this; omega)
  rw [Fintype.prod_eq_single 0 (fun j hj => (hj (h1 j)).elim),
    Measure.map_apply (ident_measurable_dyadicIncrements 0) (MeasurableSet.univ_pi hs),
    Measure.map_apply ident_continuous_eval_one.measurable (hs 0)]
  refine measure_congr ?_
  rw [Filter.eventuallyEqSet_iff]
  filter_upwards [h0] with w hw
  simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies]
  constructor
  · intro h; have := h 0
    simpa [dyadicIncrements, ident_ev_zero', ident_ev_one', hw] using this
  · intro h j; rw [h1 j]
    simpa [dyadicIncrements, ident_ev_zero', ident_ev_one', hw] using h

/-- Concatenation joins the independent vectors of dyadic increments from the two halves. -/
theorem ident_map_dyadicIncrements_renormPath (P : Measure PathSpace) [IsProbabilityMeasure P]
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (r : ℕ)
    (h : P.map (dyadicIncrements r) = Measure.pi (fun _ : Fin (2 ^ r) => ν)) :
    (renormPath P).map (dyadicIncrements (r + 1)) =
      Measure.pi (fun _ : Fin (2 ^ (r + 1)) => ν.map (fun x => x / Real.sqrt 2)) := by
  refine (Measure.pi_eq fun s hs => ?_).symm
  have hsm : ∀ i, MeasurableSet ((fun x : ℝ => x / Real.sqrt 2) ⁻¹' s i) :=
    fun i => measurableSet_preimage (by fun_prop) (hs i)
  rw [ident_prod_fin_LR r, Measure.map_apply (ident_measurable_dyadicIncrements _)
    (MeasurableSet.univ_pi hs), renormPath, Measure.map_apply continuous_concat.measurable
    ((ident_measurable_dyadicIncrements _) (MeasurableSet.univ_pi hs))]
  have hset : concat ⁻¹' (dyadicIncrements (r + 1) ⁻¹' Set.univ.pi s) =
      (dyadicIncrements r ⁻¹' Set.univ.pi
        (fun j => (fun x : ℝ => x / Real.sqrt 2) ⁻¹' s (ident_finL r j))) ×ˢ
      (dyadicIncrements r ⁻¹' Set.univ.pi
        (fun j => (fun x : ℝ => x / Real.sqrt 2) ⁻¹' s (ident_finR r j))) := by
    ext ⟨u, v⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun j => ?_, fun j => ?_⟩
      · have := h (ident_finL r j)
        rwa [ident_dyadicIncrements_concat_finL] at this
      · have := h (ident_finR r j)
        rwa [ident_dyadicIncrements_concat_finR] at this
    · rintro ⟨hu, hv⟩ i
      rcases ident_fin_cases_LR r i with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · rw [ident_dyadicIncrements_concat_finL]; exact hu j
      · rw [ident_dyadicIncrements_concat_finR]; exact hv j
  have hP (t : Fin (2 ^ r) → Set ℝ) (ht : ∀ j, MeasurableSet (t j)) :
      P (dyadicIncrements r ⁻¹' Set.univ.pi t) = ∏ j, ν (t j) := by
    rw [← Measure.map_apply (ident_measurable_dyadicIncrements r) (MeasurableSet.univ_pi ht), h,
      Measure.pi_pi]
  rw [hset, Measure.prod_prod, hP _ (fun j => hsm _), hP _ (fun j => hsm _)]
  have happly (i : Fin (2 ^ (r + 1))) :
      (ν.map (fun x => x / Real.sqrt 2)) (s i) = ν ((fun x => x / Real.sqrt 2) ⁻¹' s i) :=
    Measure.map_apply (by fun_prop) (hs i)
  simp only [happly]

/-- **Lemma 4.12**. -/
theorem Lemma_4_12 (Pr : ℕ → ProbabilityMeasure PathSpace)
    (hrec : ∀ r : ℕ, (Pr r : Measure PathSpace) = renormPath (Pr (r + 1) : Measure PathSpace))
    (h0 : ∀ r : ℕ, ∀ᵐ w ∂(Pr r : Measure PathSpace), w 0 = 0) (ℓ r : ℕ) :
    (Pr ℓ : Measure PathSpace).map (dyadicIncrements r) =
      Measure.pi (fun _ : Fin (2 ^ r) =>
        ((Pr (ℓ + r) : Measure PathSpace).map (fun w => w 1)).map
          (fun x => x / Real.sqrt (2 ^ r))) := by
  induction r generalizing ℓ with
  | zero => simpa using ident_map_dyadicIncrements_zero (Pr ℓ : Measure PathSpace) (h0 ℓ)
  | succ r ih =>
    let ν := (Pr (ℓ + 1 + r) : Measure PathSpace).map (fun w => w 1)
    let νr := ν.map (fun x => x / Real.sqrt (2 ^ r))
    have : IsProbabilityMeasure ν := by dsimp [ν]; infer_instance
    have : IsProbabilityMeasure νr := by dsimp [νr]; infer_instance
    rw [hrec ℓ, ident_map_dyadicIncrements_renormPath _ νr r (ih (ℓ + 1))]
    congr 1
    funext i
    refine Measure.ext fun B hB => ?_
    rw [Measure.map_apply (by fun_prop : Measurable (fun x : ℝ => x / Real.sqrt 2)) hB,
      show ℓ + (r + 1) = ℓ + 1 + r by omega]
    exact (ident_map_div_sqrt_succ ν r hB).symm

/-! ### Dyadic grids as finite sets of times -/

/-- The dyadic grid `{k 2^{-r} ; 0 ≤ k ≤ 2^r}` as a finite set of times. -/
def ident_dyadicFinset (r : ℕ) : Finset ℝ≥0 :=
  (Finset.range (2 ^ r + 1)).image (fun k : ℕ => (k : ℝ≥0) / 2 ^ r)

theorem ident_mem_dyadicFinset (r : ℕ) {k : ℕ} (hk : k ≤ 2 ^ r) :
    (k : ℝ≥0) / 2 ^ r ∈ ident_dyadicFinset r :=
  Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hk), rfl⟩

theorem ident_dyadicFinset_le_one (r : ℕ) : ∀ t ∈ ident_dyadicFinset r, t ≤ 1 := by
  intro t ht
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp ht
  have hk' : (k : ℝ≥0) ≤ 2 ^ r := by
    have := Finset.mem_range.mp hk; exact_mod_cast Nat.lt_succ_iff.mp this
  exact div_le_one_of_le₀ hk' (by positivity)

/-- Selection of the grid values. -/
def ident_gridSel (r : ℕ) (x : ident_dyadicFinset r → ℝ) : Fin (2 ^ r + 1) → ℝ :=
  fun i => x ⟨((i : ℕ) : ℝ≥0) / 2 ^ r, ident_mem_dyadicFinset r (Nat.lt_succ_iff.mp i.2)⟩

theorem ident_measurable_gridSel (r : ℕ) : Measurable (ident_gridSel r) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

theorem ident_dyadicGrid_eq_comp (r : ℕ) : dyadicGrid r = ident_gridSel r ∘ evalFinset (ident_dyadicFinset r) := by
  funext w i
  simp [dyadicGrid, ident_gridSel, evalFinset]

theorem ident_map_dyadicGrid_eq (r : ℕ) (P : Measure PathSpace) :
    P.map (dyadicGrid r) = (P.map (evalFinset (ident_dyadicFinset r))).map (ident_gridSel r) := by
  rw [Measure.map_map (ident_measurable_gridSel r) (ident_measurable_evalFinset _), ident_dyadicGrid_eq_comp]

/-- Brownian laws are unique (by Lemma 2.3). -/
theorem IsBrownianLaw.unique {s : ℝ} {P Q : Measure PathSpace} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hP : IsBrownianLaw s P) (hQ : IsBrownianLaw s Q) : P = Q := by
  refine Lemma_2_3 P Q fun r => ?_
  rw [ident_map_dyadicGrid_eq, ident_map_dyadicGrid_eq, hP _ (ident_dyadicFinset_le_one r),
    hQ _ (ident_dyadicFinset_le_one r)]

/-! ### Grid values as partial sums of increments -/

/-- Partial sums `k ↦ ∑_{i < k} x i`. -/
def ident_cumsum (r : ℕ) (x : Fin (2 ^ r) → ℝ) : Fin (2 ^ r + 1) → ℝ :=
  fun k => ∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ r) => (i : ℕ) < k), x i

theorem ident_measurable_cumsum (r : ℕ) : Measurable (ident_cumsum r) :=
  Measurable.of_eval fun _ => Finset.measurable_sum _ fun i _ => measurable_pi_apply i

theorem ident_dyadicGrid_eq_cumsum (r : ℕ) (w : PathSpace) (hw : w 0 = 0) :
    dyadicGrid r w = ident_cumsum r (dyadicIncrements r w) := by
  funext k
  have hk : (k : ℕ) ≤ 2 ^ r := Nat.lt_succ_iff.mp k.2
  simp only [ident_cumsum, dyadicGrid, dyadicIncrements]
  rw [Finset.sum_filter]
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => if i < (k : ℕ) then
    ev w (((i : ℝ) + 1) / 2 ^ r) - ev w ((i : ℝ) / 2 ^ r) else 0)]
  rw [← Finset.sum_filter]
  have hf : (Finset.range (2 ^ r)).filter (fun i => i < (k : ℕ)) = Finset.range k := by
    ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [hf]
  have := Finset.sum_range_sub (fun i : ℕ => ev w ((i : ℝ) / 2 ^ r)) k
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_div, ident_ev_zero', hw, sub_zero]
    at this
  exact this.symm

theorem ident_map_dyadicGrid_eq_cumsum (r : ℕ) (R : Measure PathSpace) (h0 : ∀ᵐ w ∂R, w 0 = 0) :
    R.map (dyadicGrid r) = (R.map (dyadicIncrements r)).map (ident_cumsum r) := by
  rw [Measure.map_map (ident_measurable_cumsum r) (ident_measurable_dyadicIncrements r)]
  exact Measure.map_congr (by filter_upwards [h0] with w hw using ident_dyadicGrid_eq_cumsum r w hw)

/-! ### Increments of Brownian motion on a dyadic grid -/

theorem ident_nnreal_grid_le (r : ℕ) {k m : ℕ} (h : k ≤ m) :
    (k : ℝ≥0) / 2 ^ r ≤ (m : ℝ≥0) / 2 ^ r := by
  gcongr

/-- The grid point `k 2^{-r}` as an element of the grid finset. -/
def ident_gpt (r : ℕ) (k : ℕ) (hk : k ≤ 2 ^ r) : ident_dyadicFinset r :=
  ⟨(k : ℝ≥0) / 2 ^ r, ident_mem_dyadicFinset r hk⟩

/-- The increments on the grid, as a function of the grid values. -/
def ident_incSel (r : ℕ) (x : ident_dyadicFinset r → ℝ) : Fin (2 ^ r) → ℝ :=
  fun i => x (ident_gpt r (i + 1) i.2) - x (ident_gpt r i i.2.le)

theorem ident_dyadicIncrements_eq_comp (r : ℕ) :
    dyadicIncrements r = ident_incSel r ∘ evalFinset (ident_dyadicFinset r) := by
  funext w i
  simp [dyadicIncrements, ident_incSel, evalFinset, ident_gpt]

/-- The continuous linear version of `ident_incSel`. -/
def ident_incSelCLM (r : ℕ) : (ident_dyadicFinset r → ℝ) →L[ℝ] (Fin (2 ^ r) → ℝ) :=
  ContinuousLinearMap.pi fun i =>
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ident_dyadicFinset r => ℝ) (ident_gpt r (i + 1) i.2) -
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ident_dyadicFinset r => ℝ) (ident_gpt r i i.2.le)

theorem ident_incSelCLM_apply (r : ℕ) (x : ident_dyadicFinset r → ℝ) : ident_incSelCLM r x = ident_incSel r x := rfl

theorem ident_nndist_gpt (r : ℕ) (i : Fin (2 ^ r)) :
    nndist ((ident_gpt r (i + 1) i.2 : ident_dyadicFinset r) : ℝ≥0) (ident_gpt r i i.2.le : ident_dyadicFinset r) =
      ((1 : ℝ) / 2 ^ r).toNNReal := by
  apply NNReal.eq
  rw [coe_nndist, NNReal.dist_eq, Real.coe_toNNReal _ (by positivity)]
  simp only [ident_gpt, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_ofNat]
  push_cast
  rw [abs_of_nonneg (by rw [← sub_div]; apply div_nonneg <;> simp)]
  ring

theorem ident_map_incSel_projectiveFamily (r : ℕ) :
    (BrownianReal.projectiveFamily (ident_dyadicFinset r)).map (ident_incSel r) =
      Measure.pi (fun _ : Fin (2 ^ r) => gaussianReal 0 ((1 : ℝ) / 2 ^ r).toNNReal) := by
  set μ := BrownianReal.projectiveFamily (ident_dyadicFinset r)
  have hG : HasGaussianLaw (fun x : ident_dyadicFinset r → ℝ => fun i => ident_incSel r x i) μ := by
    have := (IsGaussian.hasGaussianLaw_id (μ := μ)).map_of_measurable (ident_incSelCLM r)
      (ident_incSelCLM r).continuous.measurable
    have e : (⇑(ident_incSelCLM r) ∘ id) = fun x i => ident_incSel r x i := by funext x i; rfl
    rwa [e] at this
  have hmem : ∀ t : ident_dyadicFinset r, MemLp (fun x : ident_dyadicFinset r → ℝ => x t) 2 μ :=
    fun t => (IsGaussian.hasGaussianLaw_id.eval t).memLp_two
  have hind : iIndepFun (fun i (x : ident_dyadicFinset r → ℝ) => ident_incSel r x i) μ := by
    refine hG.iIndepFun_of_covariance_eq_zero fun i j hij => ?_
    simp only [ident_incSel]
    rw [covariance_fun_sub_fun_sub (hmem _) (hmem _) (hmem _) (hmem _)]
    simp only [μ, BrownianReal.covariance_eval_projectiveFamily, ident_gpt]
    have hij' : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
    rcases lt_or_gt_of_ne hij' with h | h
    · rw [min_eq_left (ident_nnreal_grid_le r (by omega : (i : ℕ) + 1 ≤ j + 1)),
        min_eq_left (ident_nnreal_grid_le r (by omega : (i : ℕ) + 1 ≤ j)),
        min_eq_left (ident_nnreal_grid_le r (by omega : (i : ℕ) ≤ j + 1)),
        min_eq_left (ident_nnreal_grid_le r (by omega : (i : ℕ) ≤ j))]
      ring
    · rw [min_eq_right (ident_nnreal_grid_le r (by omega : (j : ℕ) + 1 ≤ i + 1)),
        min_eq_right (ident_nnreal_grid_le r (by omega : (j : ℕ) ≤ i + 1)),
        min_eq_right (ident_nnreal_grid_le r (by omega : (j : ℕ) + 1 ≤ i)),
        min_eq_right (ident_nnreal_grid_le r (by omega : (j : ℕ) ≤ i))]
      ring
  have hmeas : ∀ i, AEMeasurable (fun x : ident_dyadicFinset r → ℝ => ident_incSel r x i) μ :=
    fun i => (Measurable.aemeasurable (by unfold ident_incSel; fun_prop))
  rw [(iIndepFun_iff_map_fun_eq_pi_map hmeas).mp hind]
  congr 1
  funext i
  have := (BrownianReal.measurePreserving_eval_sub_eval_projectiveFamily (ident_dyadicFinset r)
    (ident_gpt r (i + 1) i.2) (ident_gpt r i i.2.le)).map_eq
  rw [ident_nndist_gpt] at this
  exact this

/-! ### Scaled Wiener measure -/

theorem ident_ev_smul (σ : ℝ) (w : PathSpace) (t : ℝ) : ev (σ • w) t = σ * ev w t := by
  simp [ev]

theorem ident_isBrownianLaw_map_smul {W : Measure PathSpace} (hW : IsBrownianLaw 1 W) (σ : ℝ) :
    IsBrownianLaw σ (W.map (fun w => σ • w)) := by
  intro J hJ
  have hc : Continuous (fun w : PathSpace => σ • w) := continuous_const_smul σ
  rw [Measure.map_map (ident_measurable_evalFinset J) hc.measurable]
  have : evalFinset J ∘ (fun w : PathSpace => σ • w) = (fun x => σ • x) ∘ evalFinset J := by
    funext w t; simp [evalFinset, ident_ev_smul]
  rw [this, ← Measure.map_map (by fun_prop) (ident_measurable_evalFinset J), hW J hJ]
  simp

theorem ident_ae_zero_of_isBrownianLaw {σ : ℝ} {W : Measure PathSpace} [IsProbabilityMeasure W]
    (hW : IsBrownianLaw σ W) : ∀ᵐ w ∂W, w 0 = 0 := by
  have h1 := hW {0} (by simp)
  have hmeval : Measurable (fun x : ({0} : Finset ℝ≥0) → ℝ => x ⟨0, by simp⟩) :=
    measurable_pi_apply _
  have h2 : W.map (fun w : PathSpace => w 0) = Measure.dirac 0 := by
    have : (fun w : PathSpace => w 0) =
        (fun x : ({0} : Finset ℝ≥0) → ℝ => x ⟨0, by simp⟩) ∘ evalFinset {0} := by
      funext w; simp [evalFinset, ident_ev_zero']
    rw [this, ← Measure.map_map hmeval (ident_measurable_evalFinset _), h1,
      Measure.map_map hmeval (by fun_prop)]
    have : ((fun x : ({0} : Finset ℝ≥0) → ℝ => x ⟨0, by simp⟩) ∘ fun x => σ • x) =
        (fun y : ℝ => σ * y) ∘ (fun x : ({0} : Finset ℝ≥0) → ℝ => x ⟨0, by simp⟩) := by
      funext x; simp
    rw [this, ← Measure.map_map (by fun_prop) hmeval,
      (BrownianReal.measurePreserving_eval_projectiveFamily
        (I := ({0} : Finset ℝ≥0)) ⟨0, by simp⟩).map_eq]
    simp [gaussianReal_zero_var]
  have hm : Measurable (fun w : PathSpace => w 0) := (continuous_eval_const _).measurable
  have : W {w | w 0 ≠ 0} = 0 := by
    have hs : MeasurableSet {x : ℝ | x ≠ 0} := (measurableSet_singleton 0).compl
    rw [show {w : PathSpace | w 0 ≠ 0} = (fun w : PathSpace => w 0) ⁻¹' {x : ℝ | x ≠ 0} from rfl,
      ← Measure.map_apply hm hs, h2, Measure.dirac_apply' _ hs]
    simp
  exact ae_iff.mpr (by simpa using this)

theorem ident_map_dyadicIncrements_wiener {W : Measure PathSpace} (hW : IsBrownianLaw 1 W) (r : ℕ) :
    W.map (dyadicIncrements r) =
      Measure.pi (fun _ : Fin (2 ^ r) => gaussianReal 0 ((1 : ℝ) / 2 ^ r).toNNReal) := by
  have h1 := hW (ident_dyadicFinset r) (ident_dyadicFinset_le_one r)
  have h1' : W.map (evalFinset (ident_dyadicFinset r)) =
      BrownianReal.projectiveFamily (ident_dyadicFinset r) := by
    rw [h1]; simp
  rw [ident_dyadicIncrements_eq_comp, ← Measure.map_map (by unfold ident_incSel; fun_prop)
    (ident_measurable_evalFinset _), h1', ident_map_incSel_projectiveFamily]

/-- Section 4.6: a law on paths starting at `0` whose dyadic increments at every level `r` are
independent with law `𝒩(0, 2^{-r} σ²)` is the law of `σ B`. -/
theorem isBrownianLaw_of_dyadicIncrements {σ : ℝ} (hσ : 0 ≤ σ) (P : Measure PathSpace)
    [IsProbabilityMeasure P] (h0 : ∀ᵐ w ∂P, w 0 = 0)
    (h : ∀ r : ℕ, P.map (dyadicIncrements r) =
      Measure.pi (fun _ : Fin (2 ^ r) => (gaussianReal 0 (σ ^ 2 / 2 ^ r).toNNReal : Measure ℝ))) :
    IsBrownianLaw σ P :=
  CitedProofs.isBrownianLaw_of_dyadicIncrements_proof hσ P h0 h

/-- The one-dimensional marginals of a Brownian law. -/
theorem ident_map_eval_of_isBrownianLaw {σ : ℝ} {W : Measure PathSpace}
    (hW : IsBrownianLaw σ W) (t : ℝ≥0) (ht : t ≤ 1) :
    W.map (fun w => ev w t) = gaussianReal 0 (σ ^ 2 * (t : ℝ)).toNNReal := by
  have hmem : t ∈ ({t} : Finset ℝ≥0) := Finset.mem_singleton_self t
  have hmeval : Measurable (fun x : ({t} : Finset ℝ≥0) → ℝ => x ⟨t, hmem⟩) :=
    measurable_pi_apply _
  have e : (fun w : PathSpace => ev w t) =
      (fun x : ({t} : Finset ℝ≥0) → ℝ => x ⟨t, hmem⟩) ∘ evalFinset {t} := by
    funext w; rfl
  rw [e, ← Measure.map_map hmeval (ident_measurable_evalFinset _),
    hW {t} (by simpa using ht), Measure.map_map hmeval (by fun_prop)]
  have e2 : ((fun x : ({t} : Finset ℝ≥0) → ℝ => x ⟨t, hmem⟩) ∘ fun x => σ • x) =
      (fun y : ℝ => σ * y) ∘ (fun x : ({t} : Finset ℝ≥0) → ℝ => x ⟨t, hmem⟩) := by
    funext x; simp
  rw [e2, ← Measure.map_map (by fun_prop) hmeval,
    (BrownianReal.measurePreserving_eval_projectiveFamily
      (I := ({t} : Finset ℝ≥0)) ⟨t, hmem⟩).map_eq, gaussianReal_map_const_mul, mul_zero]
  congr 1
  apply NNReal.eq
  rw [Real.coe_toNNReal _ (by positivity)]
  rfl

/-- The limit laws under asymptotic independence of the two half-paths. -/
theorem limitLaws_of_asymptoticIndependence (S : Standing M) (hAI : S.AsymptoticallyIndependent) :
    Summable (fun i : ℕ => |S.corr i|) ∧ 0 ≤ S.sigmaSq ∧
    Tendsto (fun n : ℕ => law S.μ (fun x => S.Sn n x / Real.sqrt n)) atTop
      (𝓝 (gaussian S.sigmaSq)) ∧
    ∃ P : ProbabilityMeasure PathSpace, IsBrownianLaw (Real.sqrt S.sigmaSq) (P : Measure PathSpace) ∧
      Tendsto S.P atTop (𝓝 P) := by
  obtain ⟨hsum, hσ, -, -, -⟩ := Lemma_2_6 S
  obtain ⟨M₄, hM₄⟩ := (Corollary_3_3 S).2.2
  have hσsq : Real.sqrt S.sigmaSq ^ 2 = S.sigmaSq := Real.sq_sqrt hσ
  -- every sequence `n_l → ∞` has a subsequence along which `ℙ_n` converges to a Brownian law
  have key : ∀ n : ℕ → ℕ, Tendsto n atTop atTop → ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ Q : ProbabilityMeasure PathSpace,
        IsBrownianLaw (Real.sqrt S.sigmaSq) (Q : Measure PathSpace) ∧
        Tendsto (fun l => S.P (n (φ l))) atTop (𝓝 Q) := by
    intro n hn
    obtain ⟨φ, hφ, Pr, hconv, hrec, h0⟩ := Proposition_4_6 S hAI n hn
    have hk : Tendsto (n ∘ φ) atTop atTop := hn.comp hφ.tendsto_atTop
    have hg : ∀ r, (Pr r : Measure PathSpace).map (fun w => w 1) =
        gaussianReal 0 S.sigmaSq.toNNReal :=
      fun r => (Lemma_4_11 S (n ∘ φ) hk Pr hconv hrec h0 M₄ hM₄ r).2.2.2
    refine ⟨φ, hφ, Pr 0, ?_, ?_⟩
    · refine isBrownianLaw_of_dyadicIncrements (Real.sqrt_nonneg _) _ (h0 0) fun r => ?_
      rw [Lemma_4_12 Pr hrec h0 0 r, zero_add, hg r, gaussianReal_map_div_const]
      congr 1
      funext i
      congr 1
      · simp
      · apply NNReal.eq
        rw [NNReal.coe_div, NNReal.coe_mk, Real.coe_toNNReal _ hσ,
          Real.coe_toNNReal _ (by positivity), hσsq, Real.sq_sqrt (by positivity)]
    · simpa using hconv 0
  obtain ⟨-, -, P, hPB, -⟩ := key id tendsto_id
  have hPconv : Tendsto S.P atTop (𝓝 P) := by
    refine Filter.tendsto_of_subseq_tendsto fun ns hns => ?_
    obtain ⟨φ, -, Q, hQB, hQ⟩ := key ns hns
    have hQP : Q = P := ProbabilityMeasure.toMeasure_injective (IsBrownianLaw.unique hQB hPB)
    exact ⟨φ, hQP ▸ hQ⟩
  refine ⟨hsum, hσ, ?_, P, hPB, hPconv⟩
  have hmapP : P.map (fun w : PathSpace => w 1) = gaussian S.sigmaSq := by
    apply ProbabilityMeasure.toMeasure_injective
    change (P : Measure PathSpace).map (fun w => w 1) = gaussianReal 0 S.sigmaSq.toNNReal
    have h1 := ident_map_eval_of_isBrownianLaw hPB 1 le_rfl
    have e : (fun w : PathSpace => ev w ((1 : ℝ≥0) : ℝ)) = fun w => w 1 := by
      funext w; simp [ident_ev_one']
    rw [e] at h1
    rw [h1, NNReal.coe_one, mul_one, hσsq]
  have := ((ProbabilityMeasure.continuous_map ident_continuous_eval_one).tendsto P).comp hPconv
  rw [hmapP] at this
  refine this.congr fun n => ?_
  exact S.ident_map_P_endpoint n

/-- Items (i) and (ii) of Theorem A, by Proposition 6.1 and Theorem C. -/
theorem Theorem_A_i_ii (S : Standing M) (hSRB : SRBInput S.T S.μ) :
    Summable (fun i : ℕ => |S.corr i|) ∧ 0 ≤ S.sigmaSq ∧
    Tendsto (fun n : ℕ => law S.μ (fun x => S.Sn n x / Real.sqrt n)) atTop
      (𝓝 (gaussian S.sigmaSq)) ∧
    ∃ P : ProbabilityMeasure PathSpace, IsBrownianLaw (Real.sqrt S.sigmaSq) (P : Measure PathSpace) ∧
      Tendsto S.P atTop (𝓝 P) :=
  limitLaws_of_asymptoticIndependence S (Proposition_6_1 S hSRB)

end RenormalisationCLT
