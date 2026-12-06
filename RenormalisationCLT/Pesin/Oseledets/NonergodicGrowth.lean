import RenormalisationCLT.Pesin.Oseledets.NonergodicSpectrum
import ErgodicTheory.Lyapunov.SpectralMeasurable

/-! Countable certificates for vector growth over a nonergodic measure. -/

open MeasureTheory Filter Topology Set Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace RenormalisationCLT.Pesin

open ErgodicTheory

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {d : ℕ} [NeZero d]
  {T : X → X} {A : X → Matrix (Fin d) (Fin d) ℝ}
  {μ : Measure X} [IsProbabilityMeasure μ]

private theorem toEuclideanLin_single_entry
    (M : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    (Matrix.toEuclideanLin M (EuclideanSpace.single j (1 : ℝ))) i = M i j := by
  change (M.mulVec (Pi.single j 1)) i = M i j
  rw [Matrix.mulVec_single_one]
  rfl

private theorem ae_limsup_le_of_mem_vslow_ergodic
    (hT : Ergodic T μ) (hA : ∀ x, (A x).det ≠ 0) (hAm : Measurable A)
    (hInt : IntegrableLogNorm A μ) (hInt' : IntegrableLogNorm (fun x => (A x)⁻¹) μ) :
    ∀ᵐ x ∂μ, ∀ q : ℝ, ∀ v ∈ vslow A T (Real.exp q) x, v ≠ 0 →
      limsup (fun n : ℕ => (n : ℝ)⁻¹ *
        Real.log ‖Matrix.toEuclideanLin (cocycle A T n x) v‖) atTop ≤ q := by
  obtain ⟨χ, _, hχ⟩ := exists_lam_tendsto_singularValue hT hA hAm hInt hInt'
  have hb := limitEigenbasis_eigenpair_exp hT hA hAm hInt hInt'
  have hperp := inner_limitEigenbasis_eq_zero_of_slow hT hA hAm hInt hInt' χ hχ
  have hcut := ae_tendsto_bandProjector_cfc_indicator hT hA hAm hInt hInt'
  have hgap := topGapMassEnvelope_ae hT hA hAm hInt hInt' χ hχ
  have hgraded := forward_graded_overlap_of_topGapEnvelope χ hχ (limitEigenbasis A T) hb hcut hgap
  exact limsup_le_of_mem_vslow hT hA hAm hInt hInt' χ hχ
    (vslow_bridge_bound_of_forward_graded (A := A) χ hχ (limitEigenbasis A T) hperp hgraded)

omit [StandardBorelSpace X] [NeZero d] [IsProbabilityMeasure μ] in
private theorem tendsto_exp_smul_cocycle_apply {x : X} {v : EuclideanSpace ℝ (Fin d)}
    (hA : ∀ x, (A x).det ≠ 0) {s r : ℝ} (hrs : r < s)
    (h : ∀ᶠ n : ℕ in atTop, (n : ℝ)⁻¹ *
      Real.log ‖Matrix.toEuclideanLin (cocycle A T n x) v‖ < r) :
    Tendsto (fun n : ℕ => Real.exp (-s * n) • Matrix.toEuclideanLin (cocycle A T n x) v)
      atTop (𝓝 0) := by
  by_cases hv : v = 0
  · simp [hv]
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop (sub_pos.mpr hrs)))
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [h, eventually_gt_atTop (0 : ℕ)] with n hn hn0
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn0
  have hvn := norm_pos_iff.mpr (cocycle_apply_ne_zero (T := T) hA n x hv)
  rw [← div_eq_inv_mul] at hn
  have hlog := (div_lt_iff₀ hn').mp hn
  have hg := (Real.log_lt_iff_lt_exp hvn).mp hlog
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
  calc
    _ ≤ Real.exp (-s * n) * Real.exp (r * n) :=
      mul_le_mul_of_nonneg_left hg.le (Real.exp_pos _).le
    _ = Real.exp (-((s - r) * n)) := by rw [← Real.exp_add]; congr 1; ring

/-- On each rational slow subspace, normalized cocycles tend to zero for
any larger rational exponent. The convergence is a Borel condition on matrices. -/
theorem ae_projectedDecay_of_lt
    (hT : MeasurePreserving T μ μ) (hA : ∀ x, (A x).det ≠ 0) (hAm : Measurable A)
    (hInt : IntegrableLogNorm A μ) (hInt' : IntegrableLogNorm (fun x => (A x)⁻¹) μ)
    {q s : ℝ} (hqs : q < s) :
    ∀ᵐ x ∂μ, Tendsto (fun n : ℕ => Real.exp (-s * n) •
      (cocycle A T n x * slowProjector A T (Real.exp q) x)) atTop (𝓝 0) := by
  apply ae_of_ergodic_cocycle_components hT hInt hInt'
  · exact measurableSet_tendsto_fun (fun (n : ℕ) =>
      (measurable_const : Measurable fun _ : X => Real.exp (-s * n)).smul
      ((measurable_cocycle hAm hT.measurable n).mul
        (measurable_slowProjector A T (Real.exp q) hAm hT.measurable))) measurable_const
  · intro ν _ hν hν₁ hν₂
    filter_upwards [ae_limsup_le_of_mem_vslow_ergodic hν hA hAm hν₁ hν₂,
      isBoundedUnder_log_norm_cocycle_apply hν A hA hAm hν₁ hν₂] with x hx hb
    refine tendsto_pi_nhds.mpr fun (i : Fin d) => tendsto_pi_nhds.mpr fun (j : Fin d) => ?_
    let P := slowProjector A T (Real.exp q) x
    let v := Matrix.toEuclideanLin P (EuclideanSpace.single j (1 : ℝ))
    have hvP : v ∈ vslow A T (Real.exp q) x :=
      ⟨EuclideanSpace.single j 1, rfl⟩
    have ht : Tendsto (fun n : ℕ => Real.exp (-s * n) • Matrix.toEuclideanLin (cocycle A T n x) v)
        atTop (𝓝 0) := by
      by_cases hv : v = 0
      · simp [hv]
      obtain ⟨r, hqr, hrs⟩ := exists_between hqs
      have hev := eventually_lt_of_limsup_lt ((hx q v hvP hv).trans_lt hqr) (hb v hv).1
      exact tendsto_exp_smul_cocycle_apply hA hrs hev
    have hl := ((PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i).tendsto 0).comp ht
    rw [show (0 : Matrix (Fin d) (Fin d) ℝ) i j = (0 : EuclideanSpace ℝ (Fin d)) i from rfl]
    refine Tendsto.congr' (Eventually.of_forall fun n => ?_) hl
    let M : Matrix (Fin d) (Fin d) ℝ := Real.exp (-s * n) • (cocycle A T n x * P)
    change _ = M i j
    calc
      _ = (Matrix.toEuclideanLin M (EuclideanSpace.single j 1)) i := by
        simp only [M, map_smul, LinearMap.smul_apply, toEuclideanLin_mul_apply, v, Function.comp_apply]
      _ = _ := toEuclideanLin_single_entry M i j

end RenormalisationCLT.Pesin
