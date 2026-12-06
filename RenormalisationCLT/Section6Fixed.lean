import RenormalisationCLT.Section5
import RenormalisationCLT.Section6Tight

/-!
# Section 6.3: the fixed point equation

Proposition 6.6.  The limits are also shown to be concentrated on `𝒞₀ = {w ; w 0 = 0}`, which
the paper builds into the choice of the path space.

The diagonal extraction of the paper is replaced by the equivalent argument: the sequence
`l ↦ (ℙ_{⌊n_l/2^r⌋})_{r ≥ 0}` lies in a countable product of copies of the compact metrizable set
`closure {ℙ_n}` (Corollary 6.5 and Prokhorov's theorem), which is sequentially compact.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

noncomputable section

namespace RenormalisationCLT

variable {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-- The bounded-Lipschitz formulation of (AI) for the max product metric. -/
def Standing.AsymptoticallyIndependent (S : Standing M) : Prop :=
  Tendsto (fun m : ℕ => dBL (S.μ.map (fun x => (S.U m x, S.V m x)))
    ((S.P m : Measure PathSpace).prod (S.P m : Measure PathSpace))) atTop (𝓝 0)

theorem fixed_tendsto_div_const {u : ℕ → ℕ} (hu : Tendsto u atTop atTop) (c : ℕ) (hc : 0 < c) :
    Tendsto (fun l => u l / c) atTop atTop :=
  tendsto_atTop.2 fun b => (tendsto_atTop.1 hu (b * c)).mono fun _ hl =>
    (Nat.le_div_iff_mul_le hc).2 hl

/-- Prokhorov's theorem applied to the tight family of Corollary 6.5. -/
theorem fixed_isCompact_closure (S : Standing M) : IsCompact (closure (range S.P)) := by
  apply isCompact_closure_of_isTightMeasureSet
  convert (Corollary_6_5 S).1 using 1
  ext ν; simp

/-- The diagonal extraction (6.2): a subsequence along which all the laws `ℙ_{⌊n_l/2^r⌋}`
converge.  It is obtained at once from the compactness of a countable product of compact
metrizable sets. -/
theorem fixed_diagonal (S : Standing M) (n : ℕ → ℕ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ Pr : ℕ → ProbabilityMeasure PathSpace,
      ∀ r : ℕ, Tendsto (fun l => S.P (n (φ l) / 2 ^ r)) atTop (𝓝 (Pr r)) := by
  have hK : IsCompact (Set.pi univ fun _ : ℕ => closure (range S.P)) :=
    isCompact_univ_pi fun _ => fixed_isCompact_closure S
  obtain ⟨Pr, -, φ, hφ, hlim⟩ := hK.tendsto_subseq
    (x := fun l (r : ℕ) => S.P (n l / 2 ^ r))
    (fun l => Set.mem_univ_pi.2 fun r => subset_closure ⟨_, rfl⟩)
  exact ⟨φ, hφ, Pr, fun r => (tendsto_pi_nhds.1 hlim) r⟩

/-- The dyadic recurrence under (AI). -/
theorem Proposition_6_6_of_asymptoticIndependence
    (S : Standing M) (hAI : S.AsymptoticallyIndependent) (n : ℕ → ℕ)
    (hn : Tendsto n atTop atTop) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ Pr : ℕ → ProbabilityMeasure PathSpace,
      (∀ r : ℕ, Tendsto (fun l => S.P (n (φ l) / 2 ^ r)) atTop (𝓝 (Pr r))) ∧
      (∀ r : ℕ, (Pr r : Measure PathSpace) = renormPath (Pr (r + 1) : Measure PathSpace)) ∧
      (∀ r : ℕ, ∀ᵐ w ∂(Pr r : Measure PathSpace), w 0 = 0) := by
  unfold Standing.AsymptoticallyIndependent at hAI
  obtain ⟨φ, hφ, Pr, hPr⟩ := fixed_diagonal S n
  have hnφ : Tendsto (fun l => n (φ l)) atTop atTop := hn.comp hφ.tendsto_atTop
  obtain ⟨-, a, -, -, -, -, ha, -⟩ := S.f_holder
  have hfix : ∀ r : ℕ, (Pr r : Measure PathSpace) = renormPath (Pr (r + 1) : Measure PathSpace) := by
    intro r
    set m : ℕ → ℕ := fun l => n (φ l) / 2 ^ (r + 1) with hm_def
    set N : ℕ → ℕ := fun l => n (φ l) / 2 ^ r with hN_def
    have hm : Tendsto m atTop atTop := fixed_tendsto_div_const hnφ _ (by positivity)
    have hN : Tendsto N atTop atTop := fixed_tendsto_div_const hnφ _ (by positivity)
    have hNm : ∀ l, N l / 2 = m l := by
      intro l; simp only [hm_def, hN_def, Nat.div_div_eq_div_mul, pow_succ]
    -- `ℙ_{m_l} ⊗ ℙ_{m_l} ⇒ ℙ^{(r+1)} ⊗ ℙ^{(r+1)}`
    have h1 : Tendsto (fun l => S.P (m l)) atTop (𝓝 (Pr (r + 1))) := hPr (r + 1)
    have h2 : Tendsto (fun l => (S.P (m l)).prod (S.P (m l))) atTop
        (𝓝 ((Pr (r + 1)).prod (Pr (r + 1)))) :=
      (ProbabilityMeasure.continuous_prod.tendsto _).comp (h1.prodMk_nhds h1)
    -- Apply (AI) and Lemma 2.2 (b).
    have h3 : Tendsto (fun l => dBL (((S.P (m l)).prod (S.P (m l)) : ProbabilityMeasure _) :
        Measure (PathSpace × PathSpace))
        (law S.μ (fun x => (S.U (m l) x, S.V (m l) x)) : Measure (PathSpace × PathSpace)))
        atTop (𝓝 0) := by
      have := hAI.comp hm
      refine this.congr fun l => ?_
      simp only [Function.comp_apply, ProbabilityMeasure.toMeasure_prod, law_val]
      exact dBL_comm _ _
    have h4 := Lemma_2_2_b _ _ _ h2 h3
    -- the concatenation map
    have h5 := ((ProbabilityMeasure.continuous_map continuous_concat).tendsto _).comp h4
    have h6 : Tendsto (fun l => S.P (2 * m l)) atTop
        (𝓝 (((Pr (r + 1)).prod (Pr (r + 1))).map concat)) := by
      refine h5.congr' ?_
      filter_upwards [hm.eventually_ge_atTop 1] with l hl
      apply Subtype.ext
      simp only [Function.comp_apply]
      show _ = ((S.P (2 * m l) : Measure PathSpace))
      rw [Lemma_6_1_law S (m l) hl]
      rfl
    -- Lemma 6.2 and Lemma 2.2 (b) for the odd case
    have h7 : Tendsto (fun l => dBL (S.P (2 * m l) : Measure PathSpace)
        (S.P (N l) : Measure PathSpace)) atTop (𝓝 0) := by
      have hlim : Tendsto (fun l => 2 * a / Real.sqrt (N l)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hN))
      refine squeeze_zero' (Eventually.of_forall fun l => dBL_nonneg _ _) ?_ hlim
      filter_upwards [hN.eventually_ge_atTop 2] with l hl
      rw [dBL_comm, ← hNm l]
      exact (Lemma_6_2 S (N l) hl a ha).2
    have h8 := Lemma_2_2_b _ _ _ h6 h7
    have h9 := tendsto_nhds_unique (hPr r) h8
    rw [h9]
    simp [renormPath]
  refine ⟨φ, hφ, Pr, hPr, hfix, fun r => ?_⟩
  -- the limits are concentrated on the closed set `{w | w 0 = 0}` (portmanteau)
  have hF : IsClosed {w : PathSpace | w 0 = 0} :=
    isClosed_eq (continuous_eval_const 0) continuous_const
  have hone : ∀ N, (S.P N : Measure PathSpace) {w | w 0 = 0} = 1 := by
    intro N
    show (S.μ.map (S.W N)) {w | w 0 = 0} = 1
    rw [Measure.map_apply (S.measurable_W N) hF.measurableSet]
    have : S.W N ⁻¹' {w : PathSpace | w 0 = 0} = univ := by
      ext x; simp [Standing.W, polygonal_zero]
    rw [this, measure_univ]
  have hlim := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto (hPr r) hF
  simp only [hone, limsup_const] at hlim
  have h1 : (Pr r : Measure PathSpace) {w | w 0 = 0} = 1 := le_antisymm prob_le_one hlim
  rw [ae_iff]
  have := (prob_compl_eq_zero_iff hF.measurableSet).2 h1
  simpa [Set.compl_def] using this

/-- **Proposition 6.6** for SRB measures, by Proposition 5.1. -/
theorem Proposition_6_6 (S : Standing M) (hSRB : SRBInput S.T S.μ) (n : ℕ → ℕ)
    (hn : Tendsto n atTop atTop) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ Pr : ℕ → ProbabilityMeasure PathSpace,
      (∀ r : ℕ, Tendsto (fun l => S.P (n (φ l) / 2 ^ r)) atTop (𝓝 (Pr r))) ∧
      (∀ r : ℕ, (Pr r : Measure PathSpace) = renormPath (Pr (r + 1) : Measure PathSpace)) ∧
      (∀ r : ℕ, ∀ᵐ w ∂(Pr r : Measure PathSpace), w 0 = 0) :=
  Proposition_6_6_of_asymptoticIndependence S (Proposition_5_1 S hSRB) n hn

end RenormalisationCLT
