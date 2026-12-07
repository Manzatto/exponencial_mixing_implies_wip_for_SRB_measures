import RenormalisationCLT.Pesin.Maldonado.Lemma52

/-!
# The range of Pesin parameters in Lemma 5.1

The original version of the statement quantified over every `τ > 0`.  The pieces of an `UnstablePieces C τ ε ρ` have centres
in `𝒫_τ = {x ∈ reg ; τ ≤ 𝔯(x)}`, and `𝔯 ≤ 1` (`rad_le_one`), so for `τ > 1` there is no piece
at all; the Rokhlin identity then forces `μ 𝒦 = 0`, contradicting (U1).  Hence
`UnstablePieces C τ ε ρ` is empty for `τ > 1` (`UnstablePieces.false_of_one_lt`), and
the original formulation fails as soon as the scale hypotheses can be met and Lyapunov charts exist
(`maldonado_lemma51_false`, which uses only (a12) `exists_lyapunovCharts`).
-/

open Set Filter Topology Manifold MeasureTheory ProbabilityTheory Bundle Metric
open scoped ContDiff ENNReal

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado

universe u

section Empty

variable {M : Type u} [MetricSpace M] [MeasurableSpace M] {du ds : ℕ}

/-- For `τ > 1` the Pesin set `𝒫_τ` is empty (`𝔯 ≤ 1`). -/
theorem LyapunovCharts.pesinSet_eq_empty {T : M ≃ₜ M} {μ : Measure M} {lam δ : ℝ}
    (C : LyapunovCharts T μ lam δ du ds) {τ : ℝ} (hτ : 1 < τ) : C.pesinSet τ = ∅ := by
  ext x
  simp only [LyapunovCharts.pesinSet, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and,
    not_le]
  intro _
  exact (C.rad_le_one x).trans_lt hτ

/-- There are no unstable pieces with centres in `𝒫_τ`, `τ > 1`. -/
theorem UnstablePieces.false_of_one_lt {T : M ≃ₜ M} {μ : Measure M} {lam δ : ℝ}
    {C : LyapunovCharts T μ lam δ du ds} {τ ε ρ : ℝ} (P : UnstablePieces C τ ε ρ)
    (hτ : 1 < τ) : False := by
  have hΞ : IsEmpty P.Ξ := ⟨fun w => by
    have h := P.center_mem w
    rw [C.pesinSet_eq_empty hτ] at h
    exact h⟩
  have hζ : P.ζ = 0 := @Measure.eq_zero_of_isEmpty P.Ξ P.mΞ hΞ P.ζ
  have hK := P.disint univ MeasurableSet.univ
  rw [hζ, univ_inter] at hK
  have h0 : μ P.K = 0 := by rw [hK]; exact @lintegral_zero_measure P.Ξ P.mΞ _
  have := P.measure_K
  rw [h0] at this
  exact (not_lt_zero this).elim

end Empty

/-! ## Explicit exponential scales -/

private theorem tendsto_exp_neg_mul_nat {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => Real.exp (-(c * n))) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => c * (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hc
  exact Real.tendsto_exp_neg_atTop_nhds_zero.comp h

theorem smallO_of_eq_exp {a b : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (h : ∀ n : ℕ, a n / b n = Real.exp (-(c * n))) : SmallO a b := by
  unfold SmallO
  simp_rw [h]
  exact tendsto_exp_neg_mul_nat hc

/-- `exp (-x) / exp (-y) = exp (-(y - x)) `-type rewriting helper. -/
theorem exp_div_exp_eq {x y z : ℝ} (h : x - y = z) : Real.exp x / Real.exp y = Real.exp z := by
  rw [← Real.exp_sub, h]

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M' : Type u} [MetricSpace M'] [ChartedSpace H M']
  [RiemannianBundle (fun (x : M') ↦ TangentSpace I x)]
  [MeasurableSpace M'] [BorelSpace M'] [CompactSpace M'] [ConnectedSpace M']
  [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M']
  [IsContMDiffRiemannianBundle I ∞ E (fun (x : M') ↦ TangentSpace I x)]
  [IsRiemannianManifold I M']

theorem sqrt_deltaOf_le {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) : Real.sqrt (deltaOf ε) ≤ ε := by
  have hN : 2 ≤ bigN := by unfold bigN; norm_num
  have : deltaOf ε ≤ ε ^ 2 := by
    unfold deltaOf
    exact pow_le_pow_of_le_one h0 h1 hN
  calc Real.sqrt (deltaOf ε) ≤ Real.sqrt (ε ^ 2) := Real.sqrt_le_sqrt this
    _ = ε := Real.sqrt_sq h0

attribute [local irreducible] bigN deltaOf

/-- The formulation of Lemma 5.1 with arbitrary `τ > 0` is false (given a12). The statement is
instantiated with `τ = 2`, `D = 1`, `H_n = ∅` and explicit exponential scales
`ξ_n = e^{-(6+3β)sn}`, `ξ̄_n = e^{-3sn}`, `r̄_n = e^{-(3+β)sn}`, `l̄_n = e^{-(3+2β)sn}`
(`s = √δ`), which satisfy all the hypotheses once `ε` is small; the resulting
`UnstablePieces C 2 ε _` cannot exist. -/
theorem maldonado_lemma51_false {β : ℝ} (T : C1PlusHolderDiffeo I M' β) (μ : Measure M')
    [IsProbabilityMeasure μ] (hμ : MeasurePreserving T μ μ) (herg : Ergodic T μ)
    (_hSRB : IsSRB I β T.toHomeomorph μ) (β₀ C₀ : ℝ) (hβ₀ : 0 < β₀)
    (_hEM : EMBound 1 T μ C₀ β₀) (lam : ℝ) (hlam : IsSmallestPositiveExponent I T μ lam) :
    ¬ (∃ ε₁ > 0, ∀ ε ∈ Ioo 0 ε₁, ∀ (du ds : ℕ)
      (C : LyapunovCharts T.toHomeomorph μ lam (deltaOf ε) du ds), ∀ τ > 0, ∀ D > 0,
      ∀ (Hs : ℕ → Set M'), (∀ n, μ (Hs n) < ENNReal.ofReal (ε ^ 1000)) →
      ∀ ξ lb rb ξb : ℕ → ℝ, (∀ n, 0 < ξ n) → BoxScales β lb rb ξb →
        SmallO (fun n => Real.exp (-(β₀ * n))) (fun n => ξ n ^ (4 * (du + ds) + 2)) →
        SmallO (fun n => ξ n ^ (4 * (du + ds) + 2))
          (fun n => Real.exp (2 * Real.sqrt (deltaOf ε) * n) * ξ n) →
        SmallO (fun n => Real.exp (2 * Real.sqrt (deltaOf ε) * n) * ξ n)
          (fun n => ξb n ^ (1 + β)) →
        SmallO ξb (fun n => Real.exp (-(2 * Real.sqrt (deltaOf ε) * n))) →
        ∃ Λ : ℝ, ∃ n₀ : ℕ, ∀ n > n₀, ∃ P : UnstablePieces C τ ε (Λ * ξ n),
          -- (U3)
          (∀ w, P.cond w (Hs n) < ENNReal.ofReal ε) ∧
          -- (E1)
          ∀ Bb : BoxFamily M' du ds, IsGoodBoxFamily C τ (ε ^ 1000) D β (lb n) (rb n) (ξb n) Bb →
            ∀ w, ∃ Istar : Finset (Fin Bb.N),
              ENNReal.ofReal (1 - ε) < μ (⋃ i ∈ Istar, Bb.box C (ξb n) (rb n) i) ∧
              ∀ i ∈ Istar, ApproxMul (1 + ε)
                (P.cond w ((⇑T)^[n] ⁻¹' Bb.box C (ξb n) (rb n) i))
                (μ (Bb.box C (ξb n) (rb n) i))) := by
  rintro ⟨ε₁, hε₁, h⟩
  obtain ⟨du, ds, -, -, δ₀, hδ₀, hC⟩ := exists_lyapunovCharts T μ hμ herg lam hlam
  have hβ := T.β_pos
  have hβ1 := T.β_le_one
  set d : ℕ := du + ds with hd
  -- choice of `ε`
  set K : ℝ := 9 * (4 * (d : ℝ) + 2) with hK
  have hKpos : 0 < K := by positivity
  set ε : ℝ := min (min (ε₁ / 2) (1 / 2)) (min (δ₀ / 2) (β₀ / (2 * K))) with hεdef
  have hε0 : 0 < ε := by positivity
  have hεε₁ : ε < ε₁ := by
    have : ε ≤ ε₁ / 2 := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have hε1 : ε ≤ 1 := by
    have : ε ≤ 1 / 2 := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have hεδ₀ : ε < δ₀ := by
    have : ε ≤ δ₀ / 2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hεβ₀ : ε * K < β₀ := by
    have : ε ≤ β₀ / (2 * K) := (min_le_right _ _).trans (min_le_right _ _)
    have h2 : ε * K ≤ β₀ / (2 * K) * K := mul_le_mul_of_nonneg_right this hKpos.le
    have h3 : β₀ / (2 * K) * K = β₀ / 2 := by field_simp
    linarith
  have hδpos : 0 < deltaOf ε := deltaOf_pos hε0
  have hδlt : deltaOf ε ∈ Ioo 0 δ₀ := ⟨hδpos, (deltaOf_le hε0.le hε1).trans_lt hεδ₀⟩
  obtain ⟨C⟩ := hC _ hδlt
  set s : ℝ := Real.sqrt (deltaOf ε) with hs
  have hs0 : 0 < s := Real.sqrt_pos.mpr hδpos
  have hsε : s ≤ ε := sqrt_deltaOf_le hε0.le hε1
  -- the scales
  set e : ℝ := (6 + 3 * β) * s with he
  let ξ : ℕ → ℝ := fun n => Real.exp (-(e * n))
  let ξb : ℕ → ℝ := fun n => Real.exp (-((3 * s) * n))
  let rb : ℕ → ℝ := fun n => Real.exp (-((3 + β) * s * n))
  let lb : ℕ → ℝ := fun n => Real.exp (-((3 + 2 * β) * s * n))
  have hξ : ∀ n, 0 < ξ n := fun n => Real.exp_pos _
  have hbox : BoxScales β lb rb ξb := by
    refine ⟨fun n => ⟨Real.exp_pos _, Real.exp_pos _, Real.exp_pos _⟩,
      tendsto_exp_neg_mul_nat (by positivity), ?_, ?_, ?_⟩
    · refine smallO_of_eq_exp (c := β * s) (by positivity) fun n => ?_
      simp only [ξb, lb]
      rw [← Real.exp_mul]
      exact exp_div_exp_eq (by ring)
    · refine smallO_of_eq_exp (c := β * s) (by positivity) fun n => ?_
      exact exp_div_exp_eq (by ring)
    · refine smallO_of_eq_exp (c := β * s) (by positivity) fun n => ?_
      exact exp_div_exp_eq (by ring)
  have hs1 : SmallO (fun n => Real.exp (-(β₀ * n))) (fun n => ξ n ^ (4 * d + 2)) := by
    refine smallO_of_eq_exp (c := β₀ - (4 * d + 2) * e) ?_ fun n => ?_
    · have : (4 * (d : ℝ) + 2) * e ≤ ε * K := by
        rw [he, hK]
        have h4 : (0 : ℝ) ≤ 4 * d + 2 := by positivity
        have : (6 + 3 * β) * s ≤ 9 * ε := by nlinarith
        nlinarith
      linarith
    · simp only [ξ]
      rw [← Real.exp_nat_mul]
      exact exp_div_exp_eq (by push_cast; ring)
  have hs2 : SmallO (fun n => ξ n ^ (4 * d + 2))
      (fun n => Real.exp (2 * Real.sqrt (deltaOf ε) * n) * ξ n) := by
    refine smallO_of_eq_exp (c := (4 * d + 1) * e + 2 * s) (by positivity) fun n => ?_
    simp only [ξ]
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    exact exp_div_exp_eq (by rw [← hs]; push_cast; ring)
  have hs3 : SmallO (fun n => Real.exp (2 * Real.sqrt (deltaOf ε) * n) * ξ n)
      (fun n => ξb n ^ (1 + β)) := by
    refine smallO_of_eq_exp (c := s) hs0 fun n => ?_
    simp only [ξ, ξb]
    rw [← Real.exp_mul, ← Real.exp_add]
    exact exp_div_exp_eq (by rw [← hs, he]; ring)
  have hs4 : SmallO ξb (fun n => Real.exp (-(2 * Real.sqrt (deltaOf ε) * n))) := by
    refine smallO_of_eq_exp (c := s) hs0 fun n => ?_
    exact exp_div_exp_eq (by rw [← hs]; ring)
  obtain ⟨Λ, n₀, hP⟩ := h ε ⟨hε0, hεε₁⟩ du ds C 2 two_pos 1 one_pos (fun _ => ∅)
    (fun _ => by simp only [measure_empty]; exact ENNReal.ofReal_pos.mpr (by positivity))
    ξ lb rb ξb hξ hbox hs1 hs2 hs3 hs4
  obtain ⟨P, -⟩ := hP (n₀ + 1) (Nat.lt_succ_self n₀)
  exact P.false_of_one_lt one_lt_two

end RenormalisationCLT.Pesin.Maldonado
