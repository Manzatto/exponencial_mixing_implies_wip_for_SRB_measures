import RenormalisationCLT.Pesin.Oseledets.NonergodicSpectrum
import ErgodicTheory.Lyapunov.SpectralMeasurable

/-! Measurable finite-time and limiting spectral projections. -/

open MeasureTheory Filter Topology Set Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace RenormalisationCLT.Pesin

open ErgodicTheory

variable {X : Type*} [MeasurableSpace X] {d : ℕ} [NeZero d]
  {T : X → X} {A : X → Matrix (Fin d) (Fin d) ℝ}
  {μ : Measure X} [IsProbabilityMeasure μ]

private theorem ae_qpow_tendsto_lambdaHat [StandardBorelSpace X]
    (hT : MeasurePreserving T μ μ) (hA : ∀ x, (A x).det ≠ 0) (hAm : Measurable A)
    (hInt : IntegrableLogNorm A μ) (hInt' : IntegrableLogNorm (fun x => (A x)⁻¹) μ) :
    ∀ᵐ x ∂μ, Tendsto (fun n : ℕ => qpow A T n x) atTop (𝓝 (lambdaHat A T x)) := by
  apply ae_of_ergodic_cocycle_components hT hInt hInt'
  · exact measurableSet_tendsto_fun (measurable_qpow hAm hT.measurable)
      (measurable_lambdaHat hAm hT.measurable)
  · intro ν _ hν hν₁ hν₂
    filter_upwards [tendsto_oseledetsLimit hν hA hAm hν₁ hν₂,
      oseledetsLimit_isSelfAdjoint hν hA hAm hν₁ hν₂] with x hx hs
    simpa only [lambdaHat, ite_eq_left hs.isHermitian] using hx

/-- The limiting spectral matrix has eigenvalues `exp χᵢ(x)`, with multiplicities,
over an arbitrary invariant probability measure. -/
theorem ae_limitEigenbasis_eigenpair_exp [StandardBorelSpace X]
    (hT : MeasurePreserving T μ μ) (hA : ∀ x, (A x).det ≠ 0) (hAm : Measurable A)
    (hInt : IntegrableLogNorm A μ) (hInt' : IntegrableLogNorm (fun x => (A x)⁻¹) μ) :
    ∀ᵐ x ∂μ, ∀ i : Fin d,
      Matrix.toEuclideanLin (lambdaHat A T x) (limitEigenbasis A T x i) =
        Real.exp (lamSing A T x i) • limitEigenbasis A T x i := by
  filter_upwards [ae_qpow_tendsto_lambdaHat hT hA hAm hInt hInt',
    ae_cocycle_singularValue_spectrum hT hA hAm hInt hInt'] with x hx hσ i
  let j : Fin (Fintype.card (Fin d)) := ⟨i, by simp⟩
  have hM := (lambdaHat_isSelfAdjoint A T x).isHermitian
  have hCont := Weyl.tendsto_eigenvalues₀
    (fun n => (qpow_isSelfAdjoint A T n x).isHermitian) hM hx j
  have hExp := eigenvalues_qpow_tendsto hA j (hσ i).2
  exact (limitEigenbasis_eigenpair A T x i).trans (congrArg
    (· • limitEigenbasis A T x i) (tendsto_nhds_unique hCont hExp))

omit [NeZero d] in
private theorem cfc_indicator_Ioi_eq_one_sub (M : Matrix (Fin d) (Fin d) ℝ)
    (hM : IsSelfAdjoint M) (a : ℝ) :
    cfc (Set.indicator (Set.Ioi a) (1 : ℝ → ℝ)) M =
      1 - cfc (Set.indicator (Set.Iic a) (1 : ℝ → ℝ)) M := by
  have hEq : (fun e => (1 : ℝ → ℝ) e - Set.indicator (Set.Iic a) (1 : ℝ → ℝ) e) =
      Set.indicator (Set.Ioi a) (1 : ℝ → ℝ) := by
    funext e
    by_cases h : e ≤ a
    · simp [h, not_lt_of_ge h]
    · simp [h, lt_of_not_ge h]
  have hSub := cfc_sub (1 : ℝ → ℝ) (Set.indicator (Set.Iic a) (1 : ℝ → ℝ)) M
    continuousOn_const (Matrix.finite_real_spectrum.continuousOn _)
  rw [hEq, cfc_one (R := ℝ) (a := M) hM] at hSub
  exact hSub

/-- The finite-time fast projections converge at every fixed spectral gap
for an invariant probability, including the nonergodic case. -/
theorem ae_bandProjector_tendsto_at_gap [StandardBorelSpace X]
    (hT : MeasurePreserving T μ μ) (hA : ∀ x, (A x).det ≠ 0) (hAm : Measurable A)
    (hInt : IntegrableLogNorm A μ) (hInt' : IntegrableLogNorm (fun x => (A x)⁻¹) μ)
    {a : ℝ} (ha : 0 < a) :
    ∀ᵐ x ∂μ, (∀ i : Fin d, Real.exp (lamSing A T x i) ≠ a) →
      Tendsto (fun n : ℕ => bandProjector A T (Set.indicator (Set.Ioi a) 1) n x)
        atTop (𝓝 (cfc (Set.indicator (Set.Ioi a) (1 : ℝ → ℝ)) (lambdaHat A T x))) := by
  apply ae_of_ergodic_cocycle_components hT hInt hInt'
  · have hgap : MeasurableSet {x | ∀ i : Fin d, Real.exp (lamSing A T x i) ≠ a} := by
      rw [show {x | ∀ i : Fin d, Real.exp (lamSing A T x i) ≠ a} =
        ⋂ i : Fin d, {x | Real.exp (lamSing A T x i) ≠ a} by ext x; simp]
      exact MeasurableSet.iInter fun i =>
        (measurableSet_eq_fun (Real.measurable_exp.comp
          (measurable_cocycle_lamSing hA hAm hT.measurable i.isLt)) measurable_const).compl
    have hBand n : Measurable (fun x => bandProjector A T (Set.indicator (Set.Ioi a) 1) n x) := by
      simp_rw [bandProjector, cfc_indicator_Ioi_eq_one_sub _ (qpow_isSelfAdjoint ..)]
      exact measurable_const.sub (measurable_spectralProjector a (fun x => qpow A T n x)
        (measurable_qpow hAm hT.measurable n) (qpow_isSelfAdjoint A T n))
    have hLim : Measurable (fun x => cfc (Set.indicator (Set.Ioi a) (1 : ℝ → ℝ))
        (lambdaHat A T x)) := by
      simp_rw [← one_sub_slowProjector]
      exact measurable_const.sub (measurable_slowProjector A T a hAm hT.measurable)
    convert hgap.compl.union (measurableSet_tendsto_fun (l := atTop) hBand hLim) using 1
    ext x
    simp only [mem_ofPred_eq, mem_union, mem_compl_iff]
    exact imp_iff_not_or
  · intro ν _ hν hν₁ hν₂
    exact (ae_tendsto_bandProjector_cfc_indicator hν hA hAm hν₁ hν₂).mono fun x hx => hx a ha

end RenormalisationCLT.Pesin
