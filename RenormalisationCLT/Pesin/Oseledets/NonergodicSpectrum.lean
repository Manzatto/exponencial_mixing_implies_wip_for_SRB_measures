import RenormalisationCLT.Pesin.Oseledets.ErgodicComponents
import ErgodicTheory.Lyapunov.Filtration.FromTopGapEnvelope
import ErgodicTheory.Lyapunov.TopGapEnvelope

/-! Canonical spectral data of a cocycle over a nonergodic measure. -/

open MeasureTheory ProbabilityTheory Filter Topology Set Matrix
open scoped ENNReal Matrix.Norms.L2Operator

noncomputable section

namespace RenormalisationCLT.Pesin

open ErgodicTheory

variable {X : Type*} [MeasurableSpace X] {d : ℕ}
  {T : X → X} {A : X → Matrix (Fin d) (Fin d) ℝ}

private theorem measurable_normalized_log_singularValue (hA : ∀ x, (A x).det ≠ 0)
    (hAm : Measurable A) (hTm : Measurable T) {i : ℕ} (hi : i < d) (n : ℕ) :
    Measurable (fun x => (n : ℝ)⁻¹ * Real.log ((Matrix.toEuclideanLin (cocycle A T n x)).singularValues i)) := by
  have hEq (x : X) : (Matrix.toEuclideanLin (cocycle A T n x)).singularValues i =
      sprod A T (i + 1) n x / sprod A T i n x := by
    apply (eq_div_iff (sprod_pos hA hi.le n x).ne').2
    rw [show sprod A T (i + 1) n x =
      sprod A T i n x * (Matrix.toEuclideanLin (cocycle A T n x)).singularValues i from
        Finset.prod_range_succ _ i, mul_comm]
  simp_rw [hEq]
  exact measurable_const.mul (Real.measurable_log.comp
    ((measurable_sprod hAm hTm (i + 1) n).div (measurable_sprod hAm hTm i n)))

theorem measurable_cocycle_lamSing (hA : ∀ x, (A x).det ≠ 0) (hAm : Measurable A)
    (hTm : Measurable T) {i : ℕ} (hi : i < d) : Measurable (fun x => lamSing A T x i) :=
  (StronglyMeasurable.limUnder
    (fun n => (measurable_normalized_log_singularValue hA hAm hTm hi n).stronglyMeasurable)).measurable

theorem ae_of_ergodic_cocycle_components [StandardBorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ]
    (hT : MeasurePreserving T μ μ)
    (hInt : IntegrableLogNorm A μ) (hInt' : IntegrableLogNorm (fun x => (A x)⁻¹) μ)
    {p : X → Prop} (hp : MeasurableSet {x | p x})
    (hErg : ∀ (ν : Measure X) [IsProbabilityMeasure ν], Ergodic T ν →
      IntegrableLogNorm A ν → IntegrableLogNorm (fun x => (A x)⁻¹) ν → ∀ᵐ x ∂ν, p x) :
    ∀ᵐ x ∂μ, p x := by
  obtain ⟨B, _, idx, K, _, hK, hComp, hErgodic⟩ := exists_ergodic_disintegration hT
  let : IsMarkovKernel K := hK
  have hComp₁ : Integrable (fun x => Real.posLog ‖A x‖) (K ∘ₘ (μ.map idx)) :=
    hComp.symm ▸ hInt
  have hComp₂ : Integrable (fun x => Real.posLog ‖(A x)⁻¹‖) (K ∘ₘ (μ.map idx)) :=
    hComp.symm ▸ hInt'
  rw [← hComp]
  apply Measure.ae_comp_of_ae_ae hp
  filter_upwards [hErgodic, Measure.ae_integrable_of_integrable_comp hComp₁,
    Measure.ae_integrable_of_integrable_comp hComp₂] with a ha h₁ h₂
  exact hErg (K a) ha h₁ h₂

/-- Singular-value exponents exist and are measurable and invariant
almost everywhere for arbitrary invariant probabilities. -/
theorem ae_cocycle_singularValue_spectrum [StandardBorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] (hT : MeasurePreserving T μ μ)
    (hA : ∀ x, (A x).det ≠ 0) (hAm : Measurable A)
    (hInt : IntegrableLogNorm A μ) (hInt' : IntegrableLogNorm (fun x => (A x)⁻¹) μ) :
    ∀ᵐ x ∂μ, ∀ i : Fin d, lamSing A T (T x) i = lamSing A T x i ∧
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ *
        Real.log ((Matrix.toEuclideanLin (cocycle A T n x)).singularValues i))
        atTop (𝓝 (lamSing A T x i)) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact Eventually.of_forall fun _ i => Fin.elim0 i
  let : NeZero d := ⟨hd.ne'⟩
  apply ae_of_ergodic_cocycle_components hT hInt hInt'
  · rw [show {x | ∀ i : Fin d, lamSing A T (T x) i = lamSing A T x i ∧
        Tendsto (fun n : ℕ => (n : ℝ)⁻¹ *
          Real.log ((Matrix.toEuclideanLin (cocycle A T n x)).singularValues i))
          atTop (𝓝 (lamSing A T x i))} = ⋂ i : Fin d,
        {x | lamSing A T (T x) i = lamSing A T x i} ∩
        {x | Tendsto (fun n : ℕ => (n : ℝ)⁻¹ *
          Real.log ((Matrix.toEuclideanLin (cocycle A T n x)).singularValues i))
          atTop (𝓝 (lamSing A T x i))} by
        ext x; simp]
    refine MeasurableSet.iInter fun i => ?_
    have hs := measurable_cocycle_lamSing hA hAm hT.measurable i.isLt
    exact (measurableSet_eq_fun (hs.comp hT.measurable) hs).inter
      (measurableSet_tendsto_fun
        (fun n => measurable_normalized_log_singularValue hA hAm hT.measurable i.isLt n) hs)
  · intro ν _ hν hν₁ hν₂
    obtain ⟨χ, _, hChi⟩ := exists_lam_tendsto_singularValue hν hA hAm hν₁ hν₂
    have hνlim := ae_lamSing_eq_lam0 χ hChi
    have hAll := ae_all_iff.mpr fun i : Fin d => hChi i i.isLt
    filter_upwards [hAll, hνlim, hν.toMeasurePreserving.quasiMeasurePreserving.ae hνlim]
      with x hx hxc htc i
    exact ⟨(htc i).trans (hxc i).symm, (hxc i).symm ▸ hx i⟩

end RenormalisationCLT.Pesin
