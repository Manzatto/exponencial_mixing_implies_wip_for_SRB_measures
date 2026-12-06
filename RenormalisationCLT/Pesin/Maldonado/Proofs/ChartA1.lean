import RenormalisationCLT.Pesin.Maldonado.Basic

/-!
# (a1) `tendsto_measure_pesinSet` and (a11) `appendix_lemma`
-/

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado

variable {M : Type*} [MetricSpace M] [MeasurableSpace M]

theorem tendsto_measure_pesinSet_proof {T : M ≃ₜ M} {μ : Measure M} [IsProbabilityMeasure μ]
    {lam δ : ℝ} {du ds : ℕ} (C : LyapunovCharts T μ lam δ du ds) :
    Tendsto (fun τ => μ (C.pesinSet τ)) (𝓝[>] 0) (𝓝 1) := by
  set s : ℕ → Set M := fun n => C.pesinSet (1 / ((n : ℝ) + 1)) with hs
  have hmono : Monotone s := by
    intro m n hmn
    apply C.pesinSet_antitone
    gcongr
  have hU : ⋃ n, s n = C.reg := by
    ext x
    simp only [mem_iUnion, hs, LyapunovCharts.pesinSet, mem_ofPred_eq]
    constructor
    · rintro ⟨n, hx, -⟩; exact hx
    · intro hx
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (C.rad_pos x hx)
      exact ⟨n, hx, hn.le⟩
  have hreg : μ C.reg = 1 := by
    rw [← prob_compl_eq_zero_iff C.measurableSet_reg]; exact C.measure_reg_compl
  have hlim : Tendsto (fun n => μ (s n)) atTop (𝓝 1) := by
    rw [← hreg, ← hU]; exact tendsto_measure_iUnion_atTop hmono
  rw [tendsto_order]
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩
  · obtain ⟨N, hN⟩ := (hlim.eventually (lt_mem_nhds ha)).exists
    have hpos : (0 : ℝ) < 1 / ((N : ℝ) + 1) := by positivity
    filter_upwards [Ioc_mem_nhdsGT hpos] with τ hτ
    exact hN.trans_le (measure_mono (C.pesinSet_antitone hτ.2))
  · exact Eventually.of_forall fun τ => (prob_le_one).trans_lt ha


/-! ## (a11)

`appendix_lemma` is **false as stated**: `κ` is an arbitrary kernel, not a Markov kernel, so
`ν` need not have total mass `μ B` (counterexample: `ν = ½ δ_{w₀}`, `κ w₀ = 2 μ`, `B = univ`,
`μ A = 0.55`, `εA = 0.6`, `εB = 0.01`, `ε = 1`: then `κ w₀ A = 1.1 > 1`, so the right-hand side is
`0` while the left-hand side is `ofReal 0.39 > 0`).  With `[IsMarkovKernel κ]` it holds. -/

theorem appendix_lemma_proof' {Ξ : Type*} [MeasurableSpace Ξ] (μ : Measure M)
    [IsProbabilityMeasure μ]
    (ν : Measure Ξ) (κ : ProbabilityTheory.Kernel Ξ M) [ProbabilityTheory.IsMarkovKernel κ]
    (B : Set M)
    (hdis : ∀ E, MeasurableSet E → μ (E ∩ B) = ∫⁻ w, κ w E ∂ν)
    (A : Set M) (hA : MeasurableSet A) (εA εB ε : ℝ) (hε : 0 < ε)
    (hμA : μ A < ENNReal.ofReal εA) (hμB : ENNReal.ofReal (1 - εB) < μ B) :
    ENNReal.ofReal (1 - εB - εA / ε) ≤ ν {w | κ w A ≤ ENNReal.ofReal ε} := by
  have hεA : 0 < εA := by
    by_contra h; push Not at h; simp [ENNReal.ofReal_of_nonpos h] at hμA
  have hmeas : Measurable fun w => κ w A := κ.measurable_coe hA
  set S := {w | κ w A ≤ ENNReal.ofReal ε} with hS
  have hSm : MeasurableSet S := measurableSet_le hmeas measurable_const
  have htot : ν univ = μ B := by
    rw [← univ_inter B, hdis univ MeasurableSet.univ]; simp
  -- Markov's inequality
  have hmarkov : ENNReal.ofReal ε * ν Sᶜ ≤ μ A := by
    calc ENNReal.ofReal ε * ν Sᶜ ≤ ENNReal.ofReal ε * ν {w | ENNReal.ofReal ε ≤ κ w A} := by
          gcongr
          intro w hw; simp only [hS, mem_compl_iff, mem_ofPred_eq, not_le] at hw; exact hw.le
      _ ≤ ∫⁻ w, κ w A ∂ν := mul_meas_ge_le_lintegral hmeas _
      _ = μ (A ∩ B) := (hdis A hA).symm
      _ ≤ μ A := measure_mono inter_subset_left
  have hb : ν Sᶜ ≤ ENNReal.ofReal (εA / ε) := by
    have h1 : ENNReal.ofReal ε * ν Sᶜ ≤ ENNReal.ofReal εA := hmarkov.trans hμA.le
    rw [ENNReal.ofReal_div_of_pos hε]
    rw [ENNReal.le_div_iff_mul_le (Or.inl (by simpa using hε)) (Or.inl ENNReal.ofReal_ne_top),
      mul_comm]
    exact h1
  have hsum : ν S + ν Sᶜ = μ B := by rw [measure_add_measure_compl hSm, htot]
  have hfin : ν Sᶜ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hb
  calc ENNReal.ofReal (1 - εB - εA / ε)
      = ENNReal.ofReal (1 - εB) - ENNReal.ofReal (εA / ε) :=
        ENNReal.ofReal_sub _ (div_nonneg hεA.le hε.le)
    _ ≤ μ B - ν Sᶜ := tsub_le_tsub hμB.le hb
    _ = ν S := by rw [← hsum, ENNReal.add_sub_cancel_right hfin]

end RenormalisationCLT.Pesin.Maldonado
