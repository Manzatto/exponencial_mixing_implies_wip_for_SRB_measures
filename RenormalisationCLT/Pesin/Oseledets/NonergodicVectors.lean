import RenormalisationCLT.Pesin.Oseledets.NonergodicGrowth
import RenormalisationCLT.Pesin.Oseledets.NonergodicSpectralCuts
import ErgodicTheory.TwoSided.SpectralRank

/-! The vector form of the multiplicative ergodic theorem over arbitrary invariant measures. -/

open MeasureTheory Filter Topology Set Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace RenormalisationCLT.Pesin

open ErgodicTheory

variable {X : Type*} [MeasurableSpace X] {d : ℕ}
  {T : X → X} {A : X → Matrix (Fin d) (Fin d) ℝ} {x : X}

private theorem exists_rat_between_avoiding {a b : ℝ} (hab : a < b) {S : Set ℝ}
    (hS : S.Finite) : ∃ q : ℚ, a < (q : ℝ) ∧ (q : ℝ) < b ∧ (q : ℝ) ∉ S := by
  obtain ⟨r, har, hrb⟩ := exists_rat_btwn hab
  obtain ⟨s, hrs, hsb⟩ := exists_rat_btwn hrb
  have hrs' : r < s := by exact_mod_cast hrs
  have hpre := hS.preimage (f := fun q : ℚ => (q : ℝ)) Rat.cast_injective.injOn
  obtain ⟨q, hq, hne⟩ := (Set.Ioo_infinite hrs').exists_notMem_finite hpre
  exact ⟨q, har.trans (by exact_mod_cast hq.1), (by exact_mod_cast hq.2 : (q : ℝ) < s).trans hsb, hne⟩

private theorem eventually_log_lt_of_scaledCocycle
    (hA : ∀ x, (A x).det ≠ 0) {v : EuclideanSpace ℝ (Fin d)} (hv : v ≠ 0)
    {q s : ℝ} (hFix : Matrix.toEuclideanLin (slowProjector A T (Real.exp q) x) v = v)
    (hScale : Tendsto (fun n : ℕ => Real.exp (-s * n) •
      (cocycle A T n x * slowProjector A T (Real.exp q) x)) atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ)⁻¹ * Real.log ‖Matrix.toEuclideanLin (cocycle A T n x) v‖ < s := by
  have hApply := tendsto_toEuclideanLin_apply hScale v
  simp only [map_zero, LinearMap.zero_apply, map_smul, LinearMap.smul_apply,
    toEuclideanLin_mul_apply, hFix] at hApply
  have hNorm := hApply.norm
  rw [norm_zero] at hNorm
  filter_upwards [hNorm.eventually_lt_const zero_lt_one, eventually_gt_atTop (0 : ℕ)] with n hn hN
  have hN' : 0 < (n : ℝ) := Nat.cast_pos.mpr hN
  have hvn := norm_pos_iff.mpr (cocycle_apply_ne_zero (T := T) hA n x hv)
  have hExp : ‖Matrix.toEuclideanLin (cocycle A T n x) v‖ < Real.exp (s * n) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at hn
    have he : Real.exp (-s * n) = (Real.exp (s * n))⁻¹ := by
      rw [neg_mul, Real.exp_neg]
    rw [he, inv_mul_lt_iff₀ (Real.exp_pos _), mul_one] at hn
    exact hn
  rw [← div_eq_inv_mul, div_lt_iff₀ hN']
  exact (Real.log_lt_iff_lt_exp hvn).mpr hExp

private theorem tendsto_growth_of_maxComponent [NeZero d]
    (hA : ∀ x, (A x).det ≠ 0)
    (hEigen : ∀ i : Fin d,
      Matrix.toEuclideanLin (lambdaHat A T x) (limitEigenbasis A T x i) =
        Real.exp (lamSing A T x i) • limitEigenbasis A T x i)
    (hDecay : ∀ q s : ℚ, (q : ℝ) < (s : ℝ) →
      Tendsto (fun n : ℕ => Real.exp (-(s : ℝ) * n) •
        (cocycle A T n x * slowProjector A T (Real.exp q) x)) atTop (𝓝 0))
    (hCuts : ∀ q : ℚ, (∀ i : Fin d, Real.exp (lamSing A T x i) ≠ Real.exp q) →
      Tendsto (fun n : ℕ => bandProjector A T (Set.indicator (Set.Ioi (Real.exp q)) 1) n x)
        atTop (𝓝 (cfc (Set.indicator (Set.Ioi (Real.exp q)) (1 : ℝ → ℝ)) (lambdaHat A T x))))
    {v : EuclideanSpace ℝ (Fin d)} (hv : v ≠ 0) {i : Fin d}
    (hi : inner ℝ (limitEigenbasis A T x i) v ≠ 0)
    (hMax : ∀ j : Fin d, inner ℝ (limitEigenbasis A T x j) v ≠ 0 →
      lamSing A T x j ≤ lamSing A T x i) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * Real.log ‖Matrix.toEuclideanLin (cocycle A T n x) v‖)
      atTop (𝓝 (lamSing A T x i)) := by
  classical
  let b := limitEigenbasis A T x
  let χ (j : Fin d) := lamSing A T x j
  let L := lambdaHat A T x
  have hL := (lambdaHat_isSelfAdjoint A T x).isHermitian
  have hAction (f : ℝ → ℝ) (j : Fin d) :
      Matrix.toEuclideanLin (cfc f L) (b j) = f (Real.exp (χ j)) • b j :=
    cfc_apply_of_eigenvector L hL f (b j) (hEigen j)
  apply tendsto_order.2
  constructor
  · intro a ha
    obtain ⟨q, haq, hqi, hq⟩ := exists_rat_between_avoiding ha (Set.finite_range χ)
    let F := cfc (Set.indicator (Set.Ioi (Real.exp q)) (1 : ℝ → ℝ)) L
    have hP := hCuts q fun j hj => hq ⟨j, Real.exp_injective hj⟩
    have hF : Matrix.toEuclideanLin F (b i) = b i := by
      dsimp [F]
      rw [hAction]
      rw [Set.indicator_of_mem (Set.mem_Ioi.mpr (Real.exp_lt_exp.mpr hqi)), Pi.one_apply, one_smul]
    have hSym := Matrix.isSymmetric_toEuclideanLin_iff.mpr
      (Matrix.isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate _ _ : IsSelfAdjoint F))
    have hvF : Matrix.toEuclideanLin F v ≠ 0 := by
      intro hz
      apply hi
      change inner ℝ (b i) v = 0
      rw [← hF, hSym (b i) v, hz, inner_zero_right]
    have hCorr := tendsto_inv_mul_log_norm_bandProjector_apply A T hP hvF
    have hLower := log_add_correction_le_inv_mul_log_cocycle_apply A T hA (Real.exp_pos _) hP hvF
    have hCorr' := hCorr.const_add (q : ℝ)
    rw [add_zero] at hCorr'
    filter_upwards [hCorr'.eventually_const_lt haq, hLower] with n hn hLn
    exact hn.trans_le (by simpa only [Real.log_exp] using hLn)
  · intro a ha
    obtain ⟨s, hsi, hsa⟩ := exists_rat_btwn ha
    obtain ⟨q, hqi, hqs⟩ := exists_rat_btwn hsi
    have hFix : Matrix.toEuclideanLin (slowProjector A T (Real.exp q) x) v = v := by
      let f := Set.indicator (Set.Iic (Real.exp q)) (1 : ℝ → ℝ)
      change Matrix.toEuclideanLin (cfc f L) v = v
      calc
        _ = Matrix.toEuclideanLin (cfc f L) (∑ j, (inner ℝ (b j) v : ℝ) • b j) :=
          congrArg _ (b.sum_repr' v).symm
        _ = ∑ j, (inner ℝ (b j) v : ℝ) • b j := by
          rw [map_sum]
          apply Finset.sum_congr rfl
          intro j _
          rw [map_smul, hAction]
          by_cases hj : inner ℝ (b j) v = 0
          · simp [hj]
          · have hle : Real.exp (χ j) ≤ Real.exp q :=
              Real.exp_le_exp.mpr ((hMax j hj).trans hqi.le)
            simp [f, hle]
        _ = v := b.sum_repr' v
    exact (eventually_log_lt_of_scaledCocycle hA hv hFix (hDecay q s hqs)).mono
      fun _ hn => hn.trans hsa

attribute [local irreducible] limitEigenbasis

set_option maxRecDepth 2048 in
/-- At almost every point, every nonzero vector has a growth rate, which is
one of the singular-value exponents. Each exponent is attained by a vector. -/
theorem ae_cocycle_vector_spectrum [StandardBorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] (hT : MeasurePreserving T μ μ)
    (hA : ∀ x, (A x).det ≠ 0) (hAm : Measurable A)
    (hInt : IntegrableLogNorm A μ) (hInt' : IntegrableLogNorm (fun x => (A x)⁻¹) μ) :
    ∀ᵐ x ∂μ,
      (∀ v : EuclideanSpace ℝ (Fin d), v ≠ 0 → ∃ i : Fin d,
        Tendsto (fun n : ℕ => (n : ℝ)⁻¹ *
          Real.log ‖Matrix.toEuclideanLin (cocycle A T n x) v‖) atTop (𝓝 (lamSing A T x i))) ∧
      (∀ i : Fin d, ∃ v : EuclideanSpace ℝ (Fin d), v ≠ 0 ∧
        Tendsto (fun n : ℕ => (n : ℝ)⁻¹ *
          Real.log ‖Matrix.toEuclideanLin (cocycle A T n x) v‖) atTop (𝓝 (lamSing A T x i))) := by
  classical
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact Eventually.of_forall fun _ =>
      ⟨fun v hv => (hv (Subsingleton.elim v 0)).elim, fun i => Fin.elim0 i⟩
  let : NeZero d := ⟨hd.ne'⟩
  have hDecay := ae_all_iff.mpr fun q : ℚ => ae_all_iff.mpr fun s : ℚ => by
    by_cases hqs : (q : ℝ) < (s : ℝ)
    · exact (ae_projectedDecay_of_lt hT hA hAm hInt hInt' hqs).mono
        fun x hx (_ : (q : ℝ) < (s : ℝ)) => hx
    · exact Eventually.of_forall fun _ h => (hqs h).elim
  have hCuts := ae_all_iff.mpr fun q : ℚ =>
    ae_bandProjector_tendsto_at_gap hT hA hAm hInt hInt' (Real.exp_pos (q : ℝ))
  filter_upwards [ae_limitEigenbasis_eigenpair_exp hT hA hAm hInt hInt', hDecay, hCuts]
    with x hEigen hDx hCx
  let b := limitEigenbasis A T x
  constructor
  · intro v hv
    let J := Finset.univ.filter fun j : Fin d => inner ℝ (b j) v ≠ 0
    have hJ : J.Nonempty := by
      by_contra! h
      have hz (j : Fin d) : inner ℝ (b j) v = 0 := by
        by_contra hj
        have hj' : j ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
        rw [h] at hj'
        exact Finset.notMem_empty _ hj'
      exact hv (by simpa only [hz, zero_smul, Finset.sum_const_zero] using (b.sum_repr' v).symm)
    obtain ⟨i, hi, hmax⟩ := J.exists_max_image (fun j => lamSing A T x j) hJ
    exact ⟨i, tendsto_growth_of_maxComponent hA hEigen hDx hCx hv (Finset.mem_filter.mp hi).2
      (fun j hj => hmax j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩))⟩
  · intro i
    have hi : inner ℝ (b i) (b i) ≠ 0 := by
      rw [orthonormal_iff_ite.mp b.orthonormal]
      simp
    have hne : b i ≠ 0 := b.toBasis.ne_zero i
    have hmax (j : Fin d) (hj : inner ℝ (b j) (b i) ≠ 0) :
        lamSing A T x j ≤ lamSing A T x i := by
      have hji : j = i := by
        by_contra h
        apply hj
        rw [orthonormal_iff_ite.mp b.orthonormal, ite_eq_right h]
      subst j
      exact le_rfl
    exact ⟨b i, hne, tendsto_growth_of_maxComponent (x := x) (v := b i) (i := i)
      hA hEigen hDx hCx hne hi hmax⟩

end RenormalisationCLT.Pesin
