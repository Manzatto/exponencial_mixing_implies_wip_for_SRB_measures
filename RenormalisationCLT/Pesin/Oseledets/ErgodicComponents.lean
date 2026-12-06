import ErgodicTheory.Ergodic.Birkhoff
import RenormalisationCLT.Pesin.PlaqueDisintegration
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Ergodicity of conditional measures from a generating family of
Birkhoff averages. -/

open Function Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

noncomputable section

namespace RenormalisationCLT.Pesin

universe u

variable {X : Type u} [MeasurableSpace X] {T : X → X} {μ : Measure X}

private theorem integral_birkhoff_indicator_limit [IsFiniteMeasure μ]
    (hT : MeasurePreserving T μ μ) {S : Set X} (hS : MeasurableSet S)
    {c : ℝ} (hLim : ∀ᵐ x ∂μ, Tendsto
      (fun n => birkhoffAverage ℝ T (S.indicator (1 : X → ℝ)) n x) atTop (𝓝 c)) :
    μ.real S = c * μ.real univ := by
  let g := S.indicator (1 : X → ℝ)
  have hg : Measurable g := measurable_const.indicator hS
  have hgB (x : X) : ‖g x‖ ≤ 1 := by
    by_cases hx : x ∈ S
    · simp [g, hx]
    · simp [g, hx]
  have hAv (n : ℕ) : AEStronglyMeasurable (birkhoffAverage ℝ T g n) μ := by
    change AEStronglyMeasurable (fun x => (n : ℝ)⁻¹ • ∑ j ∈ Finset.range n, g (T^[j] x)) μ
    exact ((Finset.measurable_sum _ (fun j _ => hg.comp (hT.measurable.iterate j))).const_smul
      (n : ℝ)⁻¹).aestronglyMeasurable
  have hDom (n : ℕ) (x : X) : ‖birkhoffAverage ℝ T g n x‖ ≤ 1 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [birkhoffAverage, birkhoffSum]
    change ‖(n : ℝ)⁻¹ • ∑ j ∈ Finset.range n, g (T^[j] x)‖ ≤ 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hSumm : ‖∑ j ∈ Finset.range n, g (T^[j] x)‖ ≤ (n : ℝ) := by
      refine (norm_sum_le _ _).trans ?_
      simpa using (Finset.sum_le_sum (fun j _ => hgB (T^[j] x)) :
        ∑ j ∈ Finset.range n, ‖g (T^[j] x)‖ ≤ ∑ _j ∈ Finset.range n, (1 : ℝ))
    exact (mul_le_mul_of_nonneg_left hSumm (by positivity)).trans_eq
      (inv_mul_cancel₀ (by positivity : (n : ℝ) ≠ 0))
  have hIntegrable : Integrable g μ :=
    Integrable.of_bound hg.aestronglyMeasurable 1 (Eventually.of_forall hgB)
  have hIntegrals (n : ℕ) (hn : 0 < n) :
      ∫ x, birkhoffAverage ℝ T g n x ∂μ = μ.real S := by
    change ∫ x, (n : ℝ)⁻¹ • ∑ j ∈ Finset.range n, g (T^[j] x) ∂μ = _
    have hCompose (j : ℕ) : Integrable (fun x => g (T^[j] x)) μ :=
      (hT.iterate j).integrable_comp_of_integrable hIntegrable
    rw [integral_smul, MeasureTheory.integral_finsetSum _ (fun j _ => hCompose j)]
    have hI (j : ℕ) : ∫ x, g (T^[j] x) ∂μ = μ.real S := by
      calc
        _ = ∫ x, g x ∂(μ.map (T^[j])) :=
          (integral_map (hT.iterate j).measurable.aemeasurable hg.aestronglyMeasurable).symm
        _ = _ := by rw [(hT.iterate j).map_eq]; exact integral_indicator_one hS
    simp only [hI, Finset.sum_const, Finset.card_range, nsmul_eq_mul, smul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ (by positivity : (n : ℝ) ≠ 0), one_mul]
  have hConv := tendsto_integral_of_dominated_convergence (μ := μ) (fun _ => 1) hAv
    (integrable_const 1) (fun n => Eventually.of_forall (hDom n)) hLim
  have hConv' : Tendsto (fun _ : ℕ => μ.real S) atTop (𝓝 (c * μ.real univ)) := by
    have hev : (fun n => ∫ x, birkhoffAverage ℝ T g n x ∂μ) =ᶠ[atTop] fun _ => μ.real S :=
      (eventually_gt_atTop 0).mono hIntegrals
    simpa only [integral_const, smul_eq_mul, mul_comm c] using hConv.congr' hev
  exact tendsto_nhds_unique tendsto_const_nhds hConv'

/-- Constant Birkhoff limits of indicators on a generating π-system
characterize ergodicity for a probability-preserving map. -/
theorem ergodic_of_constant_birkhoff_indicators
    [IsProbabilityMeasure μ] (hT : MeasurePreserving T μ μ)
    {C : Set (Set X)} (hC : ‹MeasurableSpace X› = MeasurableSpace.generateFrom C)
    (hPi : IsPiSystem C)
    (hLimit : ∀ S ∈ C, ∃ c : ℝ, ∀ᵐ x ∂μ, Tendsto
      (fun n => birkhoffAverage ℝ T (S.indicator (1 : X → ℝ)) n x) atTop (𝓝 c)) :
    Ergodic T μ := by
  refine Ergodic.of_preimage_eq hT fun A hA hInv => ?_
  have hTA : MeasurePreserving T (μ.restrict A) (μ.restrict A) := by
    simpa only [hInv] using hT.restrict_preimage hA
  have hEq : μ.restrict A = μ A • μ := by
    refine ext_of_generate_finite C hC hPi ?_ ?_
    · intro S hS
      have hSm : MeasurableSet S := hC.symm ▸ MeasurableSpace.measurableSet_generateFrom hS
      obtain ⟨c, hc⟩ := hLimit S hS
      have hm := integral_birkhoff_indicator_limit hT hSm hc
      rw [probReal_univ, mul_one] at hm
      have hma := integral_birkhoff_indicator_limit hTA hSm (ae_restrict_of_ae hc)
      change (μ.restrict A S).toReal = _ at hma
      rw [measureReal_restrict_apply_univ, ← hm] at hma
      rw [_root_.smul_apply, smul_eq_mul]
      refine (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (ENNReal.mul_ne_top (measure_ne_top _ _)
        (measure_ne_top _ _))).mp ?_
      rw [ENNReal.toReal_mul, hma]
      simp only [measureReal_def, mul_comm]
    · rw [Measure.restrict_apply_univ, _root_.smul_apply, smul_eq_mul, measure_univ, mul_one]
  have hm : μ A = μ A * μ A := by
    have h := congrArg (fun ν : Measure X => ν A) hEq
    simpa only [Measure.restrict_apply hA, inter_self, _root_.smul_apply, smul_eq_mul] using h
  have hmR : μ.real A = μ.real A * μ.real A := by
    simpa only [measureReal_def, ENNReal.toReal_mul] using congrArg ENNReal.toReal hm
  have hCases : μ.real A = 0 ∨ μ.real A = 1 := by
    have h : μ.real A * (μ.real A - 1) = 0 := by nlinarith only [hmR]
    exact (mul_eq_zero.mp h).imp id sub_eq_zero.mp
  rw [eventuallyEmptyOrUniv_iff]
  rcases hCases with hz | ho
  · refine Or.inr (ae_iff.mpr ?_)
    change μ {x | ¬ x ∉ A} = 0
    simp only [not_not]
    exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp hz
  · refine Or.inl (ae_iff.mpr ?_)
    have hOne : μ A = 1 := by
      have h := congrArg ENNReal.ofReal ho
      simpa only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _), ENNReal.ofReal_one] using h
    change μ Aᶜ = 0
    rw [measure_compl hA (measure_ne_top _ _), measure_univ, hOne, tsub_self]

private theorem exists_countable_measurable_piSystem [MeasurableSpace.CountablyGenerated X] :
    ∃ C : Set (Set X), C.Countable ∧ ‹MeasurableSpace X› = MeasurableSpace.generateFrom C ∧ IsPiSystem C := by
  classical
  let gen := MeasurableSpace.natGeneratingSequence X
  let f (s : Finset ℕ) := ⋂ n ∈ s, gen n
  let C := range f
  refine ⟨C, countable_range _, ?_, ?_⟩
  · apply le_antisymm
    · rw [← MeasurableSpace.generateFrom_natGeneratingSequence X]
      apply MeasurableSpace.generateFrom_mono
      rintro _ ⟨n, rfl⟩
      exact ⟨{n}, by simp [f, gen]⟩
    · refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨s, rfl⟩
      exact MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ =>
        MeasurableSpace.measurableSet_natGeneratingSequence n
  · rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ _
    refine ⟨s ∪ t, ?_⟩
    ext x
    simp only [f, mem_iInter₂, Finset.mem_union, mem_inter_iff]
    exact ⟨fun h => ⟨fun n hn => h n (Or.inl hn), fun n hn => h n (Or.inr hn)⟩,
      fun h n hn => hn.elim (h.1 n) (h.2 n)⟩

private theorem ae_condDistrib_measurePreserving
    [StandardBorelSpace X] [Nonempty X] [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ)
    {A : Type*} [MeasurableSpace A] {idx : X → A} (hIdx : Measurable idx)
    (hInv : idx ∘ T =ᵐ[μ] idx) :
    ∀ᵐ a ∂μ.map idx, MeasurePreserving T (condDistrib id idx μ a) (condDistrib id idx μ a) := by
  have hJoint : μ.map (fun x => (idx x, T x)) = μ.map (fun x => (idx x, x)) := by
    calc
      _ = μ.map ((fun x => (idx x, x)) ∘ T) := by
        apply Measure.map_congr
        filter_upwards [hInv] with a ha
        exact Prod.ext ha.symm rfl
      _ = _ := by
        have hp : Measurable (fun x => (idx x, x)) := hIdx.prodMk measurable_id
        rw [← Measure.map_map hp hT.measurable, hT.map_eq]
  have hSame : condDistrib T idx μ =ᵐ[μ.map idx] condDistrib id idx μ := by
    apply condDistrib_ae_eq_of_measure_eq_compProd hIdx.aemeasurable hT.measurable.aemeasurable
    exact hJoint.trans (compProd_map_condDistrib hIdx.aemeasurable measurable_id.aemeasurable).symm
  have hMap := condDistrib_comp (μ := μ) (X := idx) (Y := id)
    hIdx.aemeasurable measurable_id.aemeasurable hT.measurable
  filter_upwards [hSame.symm.trans hMap] with a ha
  exact ⟨hT.measurable, (Kernel.map_apply _ hT.measurable a).symm.trans ha.symm⟩

private theorem ae_condDistrib_fiber
    [StandardBorelSpace X] [Nonempty X] [IsFiniteMeasure μ]
    {A : Type*} [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]
    {idx : X → A} (hIdx : Measurable idx) :
    ∀ᵐ a ∂μ.map idx, ∀ᵐ x ∂condDistrib id idx μ a, idx x = a := by
  have hSelf := condDistrib_self (μ := μ) (Y := idx) hIdx.aemeasurable
  have hMap := condDistrib_comp (μ := μ) (X := idx) (Y := id)
    hIdx.aemeasurable measurable_id.aemeasurable hIdx
  filter_upwards [hMap.symm.trans hSelf] with a ha
  have hEq : (condDistrib id idx μ a).map idx = Measure.dirac a :=
    (Kernel.map_apply _ hIdx a).symm.trans (ha.trans (Kernel.id_apply _))
  have hSingleton : MeasurableSet ({a} : Set A) := measurableSet_singleton _
  apply (mem_ae_iff_prob_eq_one (hIdx hSingleton)).mpr
  rw [← Measure.map_apply hIdx hSingleton, hEq, Measure.dirac_apply' _ hSingleton,
    indicator_of_mem (mem_singleton _)]; rfl

set_option maxHeartbeats 800000 in
/-- A measure-preserving transformation on a standard Borel probability
space disintegrates into ergodic probabilities. The index records the
Birkhoff limits of indicators of a countable generating π-system. -/
theorem exists_ergodic_disintegration [StandardBorelSpace X] [IsProbabilityMeasure μ]
    (hT : MeasurePreserving T μ μ) :
    ∃ (A : Type u) (_ : MeasurableSpace A) (idx : X → A) (K : Kernel A X), Measurable idx ∧
      IsMarkovKernel K ∧ K ∘ₘ (μ.map idx) = μ ∧ ∀ᵐ a ∂μ.map idx, Ergodic T (K a) := by
  classical
  let : Nonempty X := nonempty_of_isProbabilityMeasure μ
  obtain ⟨C, hCount, hC, hPi⟩ := exists_countable_measurable_piSystem (X := X)
  let : Countable C := hCount.to_subtype
  let g (S : C) := (S : Set X).indicator (1 : X → ℝ)
  have hgMeas (S : C) : Measurable (g S) := measurable_const.indicator
    (hC.symm ▸ MeasurableSpace.measurableSet_generateFrom S.2)
  have hInt (S : C) : Integrable (g S) μ := by
    apply Integrable.of_bound (hgMeas S).aestronglyMeasurable 1
    apply Eventually.of_forall
    intro x
    by_cases hx : x ∈ (S : Set X) <;> simp [g, hx]
  let A := C → ℝ
  let idx (x : X) (S : C) := (μ[g S | MeasurableSpace.invariants T]) x
  have hIdx : Measurable idx := Measurable.of_eval fun S =>
    (stronglyMeasurable_condExp.mono (MeasurableSpace.invariants_le T)).measurable
  have hInv : idx ∘ T =ᵐ[μ] idx := by
    have h := ae_all_iff.mpr fun (S : C) => ErgodicTheory.condExp_invariants_comp_self hT (hInt S)
    exact h.mono fun _ hx => funext hx
  let K := condDistrib id idx μ
  have hDis : K ∘ₘ (μ.map idx) = μ := by
    rw [show K = condDistrib id idx μ from rfl,
      condDistrib_comp_map hIdx.aemeasurable measurable_id.aemeasurable, Measure.map_id]
  have hLim : ∀ᵐ x ∂μ, ∀ S : C, Tendsto (fun n => birkhoffAverage ℝ T (g S) n x) atTop
      (𝓝 (idx x S)) :=
    ae_all_iff.mpr fun S => ErgodicTheory.tendsto_birkhoffAverage_ae hT (hInt S)
  refine ⟨A, inferInstance, idx, K, hIdx, inferInstance, hDis, ?_⟩
  rw [← hDis] at hLim
  filter_upwards [Measure.ae_ae_of_ae_comp hLim,
    ae_condDistrib_fiber hIdx,
    ae_condDistrib_measurePreserving hT hIdx hInv] with a ha hFiber hTa
  refine ergodic_of_constant_birkhoff_indicators hTa hC hPi fun S hS => ⟨a ⟨S, hS⟩, ?_⟩
  filter_upwards [ha, hFiber] with x hx hxa
  simpa only [g, hxa] using hx ⟨S, hS⟩

end RenormalisationCLT.Pesin
