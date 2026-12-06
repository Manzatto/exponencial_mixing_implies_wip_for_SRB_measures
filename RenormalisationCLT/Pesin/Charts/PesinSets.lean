import RenormalisationCLT.Pesin.Charts.LyapunovPackage

/-!
# Pesin sets

* `ae_forall_iterate` : an a.e. property holds a.e. along whole two-sided orbits.
* `exists_compact_pesin_sets` : for a measurable `K : X → ℝ` and an a.e. property `G`, on a
  space whose (finite) measure is inner regular for compact sets (e.g. `X` Polish or compact
  metric, Borel), there are compact sets `Λ ℓ`, increasing in `ℓ`, with `K ≤ ℓ` and `G` on
  `Λ ℓ`, and `μ (Λ ℓ) → μ univ`.
* `exists_lyapunov_pesin_sets` : the combination with `exists_lyapunov_norm` — compact Pesin
  sets `Λ ℓ` on which all Lyapunov-norm estimates hold uniformly, along the whole two-sided
  orbit, with `K(T^{±n} x) ≤ ℓ e^{εn}`.
-/

open MeasureTheory Filter Topology Matrix ErgodicTheory Set
open scoped ENNReal Matrix.Norms.L2Operator

noncomputable section

set_option linter.unusedSectionVars false

namespace RenormalisationCLT.PesinCharts

variable {X : Type*} [MeasurableSpace X]

/-- An a.e. property holds a.e. along the whole two-sided orbit. -/
theorem ae_forall_iterate {μ : Measure X} {T : X ≃ᵐ X} (hmp : MeasurePreserving T μ μ)
    {p : X → Prop} (hp : ∀ᵐ x ∂μ, p x) :
    ∀ᵐ x ∂μ, ∀ n : ℕ, p ((⇑T)^[n] x) ∧ p ((⇑T.symm)^[n] x) := by
  have hS : MeasurePreserving T.symm μ μ := hmp.symm T
  rw [ae_all_iff]
  intro n
  filter_upwards [(hmp.iterate n).quasiMeasurePreserving.ae hp,
    (hS.iterate n).quasiMeasurePreserving.ae hp] with x h1 h2
  exact ⟨h1, h2⟩

/-- **Compact Pesin sets.**  Given a measurable `K` and an a.e. property `G`, there are compact
sets `Λ ℓ`, increasing, with `K x ≤ ℓ` and `G x` for `x ∈ Λ ℓ`, and `μ (Λ ℓ) → μ univ`. -/
theorem exists_compact_pesin_sets [TopologicalSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    [μ.InnerRegularCompactLTTop] {K : X → ℝ} (hK : Measurable K) {G : X → Prop}
    (hG : ∀ᵐ x ∂μ, G x) :
    ∃ Λ : ℕ → Set X, (∀ ℓ, IsCompact (Λ ℓ)) ∧ Monotone Λ ∧
      (∀ ℓ, ∀ x ∈ Λ ℓ, K x ≤ ℓ ∧ G x) ∧
      Tendsto (fun ℓ => μ (Λ ℓ)) atTop (𝓝 (μ univ)) := by
  set G' : Set X := (toMeasurable μ {x | ¬ G x})ᶜ
  have hG'm : MeasurableSet G' := (measurableSet_toMeasurable _ _).compl
  have hG'sub : ∀ x ∈ G', G x := fun x hx => by
    by_contra h; exact hx (subset_toMeasurable μ _ h)
  have hG'null : μ G'ᶜ = 0 := by
    simp only [G', compl_compl, measure_toMeasurable]; exact ae_iff.1 hG
  set S : ℕ → Set X := fun ℓ => {x | K x ≤ ℓ} ∩ G'
  have hSm : ∀ ℓ, MeasurableSet (S ℓ) := fun ℓ =>
    (measurableSet_le hK measurable_const).inter hG'm
  have hSmono : Monotone S := fun i j hij x hx =>
    ⟨le_trans (show K x ≤ i from hx.1) (by exact_mod_cast hij), hx.2⟩
  have hSU : μ (⋃ ℓ, S ℓ) = μ univ := by
    have : (⋃ ℓ, S ℓ) = G' := by
      ext x; simp only [mem_iUnion, S, mem_inter_iff, mem_ofPred_eq]
      exact ⟨fun ⟨_, h⟩ => h.2, fun h => ⟨⌈K x⌉₊, Nat.le_ceil _, h⟩⟩
    rw [this]
    refine le_antisymm (measure_mono (subset_univ _)) ?_
    calc μ univ ≤ μ G' + μ G'ᶜ := by rw [← union_compl_self G']; exact measure_union_le _ _
      _ = μ G' := by rw [hG'null, add_zero]
  have hpos : ∀ ℓ : ℕ, ENNReal.ofReal (1 / ((ℓ : ℝ) + 1)) ≠ 0 := fun ℓ => by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
  choose C hCS hCc hCμ using fun ℓ =>
    (hSm ℓ).exists_isCompact_lt_add (μ := μ) (measure_ne_top _ _) (hpos ℓ)
  set Λ : ℕ → Set X := fun ℓ => ⋃ j ∈ Finset.range (ℓ + 1), C j
  have hΛS : ∀ ℓ, Λ ℓ ⊆ S ℓ := fun ℓ x hx => by
    simp only [Λ, mem_iUnion, Finset.mem_range] at hx
    obtain ⟨j, hj, hx⟩ := hx
    exact hSmono (Nat.lt_succ_iff.1 hj) (hCS j hx)
  have hΛmono : Monotone Λ := fun i j hij => by
    intro x hx
    simp only [Λ, mem_iUnion, Finset.mem_range] at hx ⊢
    obtain ⟨k, hk, hx⟩ := hx
    exact ⟨k, by omega, hx⟩
  refine ⟨Λ, fun ℓ => (Finset.range (ℓ + 1)).isCompact_biUnion fun j _ => hCc j, hΛmono,
    fun ℓ x hx => ⟨(hΛS ℓ hx).1, hG'sub x (hΛS ℓ hx).2⟩, ?_⟩
  have hlim := tendsto_measure_iUnion_atTop (μ := μ) hΛmono
  suffices h : μ (⋃ ℓ, Λ ℓ) = μ univ by rwa [h] at hlim
  refine le_antisymm (measure_mono (subset_univ _)) ?_
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (show (0 : ℝ) < δ from hδ)
  have hSlim := tendsto_measure_iUnion_atTop (μ := μ) hSmono
  rw [hSU] at hSlim
  refine le_of_tendsto' hSlim fun ℓ => ?_
  rcases le_total m ℓ with hmℓ | hℓm
  · calc μ (S ℓ) ≤ μ (C ℓ) + ENNReal.ofReal (1 / ((ℓ : ℝ) + 1)) := (hCμ ℓ).le
      _ ≤ μ (⋃ ℓ, Λ ℓ) + δ := by
        gcongr
        · exact (subset_iUnion₂ (s := fun j (_ : j ∈ Finset.range (ℓ + 1)) => C j) ℓ
            (Finset.mem_range.2 (Nat.lt_succ_self ℓ))).trans (subset_iUnion Λ ℓ)
        · rw [← ENNReal.ofReal_coe_nnreal]
          refine ENNReal.ofReal_le_ofReal (le_trans ?_ hm.le)
          gcongr
  · calc μ (S ℓ) ≤ μ (S m) := measure_mono (hSmono hℓm)
      _ ≤ μ (C m) + ENNReal.ofReal (1 / ((m : ℝ) + 1)) := (hCμ m).le
      _ ≤ μ (⋃ ℓ, Λ ℓ) + δ := by
        gcongr
        · exact (subset_iUnion₂ (s := fun j (_ : j ∈ Finset.range (m + 1)) => C j) m
            (Finset.mem_range.2 (Nat.lt_succ_self m))).trans (subset_iUnion Λ m)
        · rw [← ENNReal.ofReal_coe_nnreal]
          exact ENNReal.ofReal_le_ofReal hm.le

variable {d : ℕ} {A P : X → Matrix (Fin d) (Fin d) ℝ} {T : X ≃ᵐ X}

/-- The pointwise Lyapunov-norm estimates of `exists_lyapunov_norm`, at a point `x`, with
comparison constant `k`. -/
def LyapEstimates (A P : X → Matrix (Fin d) (Fin d) ℝ) (T : X ≃ᵐ X) (lam ε : ℝ) (x : X)
    (k : ℝ) : Prop :=
  (∀ v, lyapSq A P T (lam - ε) ε x v ≠ ⊤) ∧
  (∀ v, ‖v‖ ≤ Real.sqrt 2 * lyapNorm A P T (lam - ε) ε x v) ∧
  (∀ v, lyapNorm A P T (lam - ε) ε x v ≤ k * ‖v‖) ∧
  (∀ v, act (P x) v = v → Real.exp (lam - ε) * lyapNorm A P T (lam - ε) ε x v ≤
    lyapNorm A P T (lam - ε) ε (T x) (act (A x) v)) ∧
  (∀ v, act (P x) v = 0 →
    lyapNorm A P T (lam - ε) ε (T x) (act (A x) v) ≤ Real.exp ε * lyapNorm A P T (lam - ε) ε x v)

theorem LyapEstimates.mono {lam ε : ℝ} {x : X} {k k' : ℝ} (h : LyapEstimates A P T lam ε x k)
    (hk : k ≤ k') : LyapEstimates A P T lam ε x k' :=
  ⟨h.1, h.2.1, fun v => (h.2.2.1 v).trans (mul_le_mul_of_nonneg_right hk (norm_nonneg _)),
    h.2.2.2⟩

/-- **Lyapunov norms on compact Pesin sets** (hypotheses as in `exists_lyapunov_norm`, plus a
topology for which the finite measure `μ` is inner regular on compacts).  There are compact
sets `Λ ℓ`, increasing in `ℓ`, with `μ (Λ ℓ) → 1`, such that for `x ∈ Λ ℓ` and every `n`, the
Lyapunov-norm estimates hold at `Tⁿx` and `T⁻ⁿx` with the uniform constant `ℓ e^{εn}`. -/
theorem exists_lyapunov_pesin_sets [TopologicalSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    [μ.InnerRegularCompactLTTop] (hT : Ergodic T μ)
    (hA : ∀ x, (A x).det ≠ 0) (hAm : Measurable A) (hPm : Measurable P)
    (hint : IntegrableLogNorm A μ) (hint' : IntegrableLogNorm (fun x => (A x)⁻¹) μ)
    {lam ε : ℝ} (hε : 0 < ε)
    (hcomm : ∀ᵐ x ∂μ, A x * P x = P (T x) * A x)
    (hu : ∀ᵐ x ∂μ, ∀ v, ∀ δ > 0, ∃ C, ∀ n : ℕ,
      ‖act (bwdIt A T n x) (act (P x) v)‖ ≤ C * Real.exp (-((lam - δ) * n)))
    (hcs : ∀ᵐ x ∂μ, ∀ v, ∀ δ > 0, ∃ C, ∀ n : ℕ,
      ‖act (fwdIt A T n x) (v - act (P x) v)‖ ≤ C * Real.exp (δ * n)) :
    ∃ Λ : ℕ → Set X, (∀ ℓ, IsCompact (Λ ℓ)) ∧ Monotone Λ ∧
      Tendsto (fun ℓ => μ (Λ ℓ)) atTop (𝓝 1) ∧
      ∀ ℓ, ∀ x ∈ Λ ℓ, ∀ n : ℕ,
        LyapEstimates A P T lam ε ((⇑T)^[n] x) (ℓ * Real.exp (ε * n)) ∧
        LyapEstimates A P T lam ε ((⇑T.symm)^[n] x) (ℓ * Real.exp (ε * n)) := by
  obtain ⟨K, hKm, hK1, hKT, hKS, hest⟩ :=
    exists_lyapunov_norm hT hA hAm hPm hint hint' hε hcomm hu hcs
  have hmp : MeasurePreserving T μ μ := hT.toMeasurePreserving
  have horb := ae_forall_iterate hmp (p := fun x => LyapEstimates A P T lam ε x (K x)) hest
  obtain ⟨Λ, hc, hmono, hprop, hlim⟩ := exists_compact_pesin_sets hKm horb
  refine ⟨Λ, hc, hmono, by simpa using hlim, fun ℓ x hx n => ?_⟩
  obtain ⟨hKx, hG⟩ := hprop ℓ x hx
  have hKx0 : 0 ≤ K x := zero_le_one.trans (hK1 x)
  have hfwd : K ((⇑T)^[n] x) ≤ ℓ * Real.exp (ε * n) := by
    have : K ((⇑T)^[n] x) ≤ Real.exp (ε * n) * K x := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        refine (hKT _).trans ?_
        calc Real.exp ε * K ((⇑T)^[n] x) ≤ Real.exp ε * (Real.exp (ε * n) * K x) :=
              mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le
          _ = _ := by rw [← mul_assoc, ← Real.exp_add]; push_cast; ring_nf
    calc _ ≤ Real.exp (ε * n) * K x := this
      _ ≤ Real.exp (ε * n) * ℓ := mul_le_mul_of_nonneg_left hKx (Real.exp_pos _).le
      _ = _ := mul_comm _ _
  have hbwd : K ((⇑T.symm)^[n] x) ≤ ℓ * Real.exp (ε * n) := by
    have : K ((⇑T.symm)^[n] x) ≤ Real.exp (ε * n) * K x := by
      clear hfwd
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        refine (hKS _).trans ?_
        calc Real.exp ε * K ((⇑T.symm)^[n] x) ≤ Real.exp ε * (Real.exp (ε * n) * K x) :=
              mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le
          _ = _ := by rw [← mul_assoc, ← Real.exp_add]; push_cast; ring_nf
    calc _ ≤ Real.exp (ε * n) * K x := this
      _ ≤ Real.exp (ε * n) * ℓ := mul_le_mul_of_nonneg_left hKx (Real.exp_pos _).le
      _ = _ := mul_comm _ _
  exact ⟨((hG n).1).mono hfwd, ((hG n).2).mono hbwd⟩

end RenormalisationCLT.PesinCharts
