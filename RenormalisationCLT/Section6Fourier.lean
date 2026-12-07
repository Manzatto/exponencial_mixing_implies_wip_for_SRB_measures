import RenormalisationCLT.Cited

/-!
# Section 4.4: the renormalisation map and the Fourier-based metric

Equation (28), the invariance of `𝓜_v` under `ℛ`, and Lemma 4.9.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

noncomputable section

namespace RenormalisationCLT

theorem fourier_measurable_renorm_fun :
    Measurable (fun p : ℝ × ℝ => (p.1 + p.2) / Real.sqrt 2) := by fun_prop

/-- Equation (28). -/
theorem charFun_renorm (ν : Measure ℝ) [IsProbabilityMeasure ν] (s : ℝ) :
    charFun (renorm ν) s = charFun ν (s / Real.sqrt 2) ^ 2 := by
  have h : (fun p : ℝ × ℝ => (p.1 + p.2) / Real.sqrt 2) =
      (fun x : ℝ => (Real.sqrt 2)⁻¹ * x) ∘ (fun p : ℝ × ℝ => p.1 + p.2) := by
    funext p; simp [div_eq_inv_mul]
  rw [renorm, h, ← Measure.map_map (by fun_prop) (by fun_prop), charFun_map_mul,
    charFun_map_add_prod_eq_mul]
  simp [div_eq_inv_mul, sq]

theorem isProbabilityMeasure_renorm (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (renorm ν) :=
  inferInstanceAs (IsProbabilityMeasure ((ν.prod ν).map _))

/-! ### Moments of elements of `𝓜_v` -/

theorem fourier_abs_le_one_add_abs_pow_three (x : ℝ) : |x| ≤ 1 + |x| ^ 3 := by
  have ha := abs_nonneg x
  nlinarith [mul_nonneg ha (sq_nonneg (|x| - 1)), sq_nonneg (|x| - 1), sq_nonneg |x|]

theorem fourier_sq_le_one_add_abs_pow_three (x : ℝ) : x ^ 2 ≤ 1 + |x| ^ 3 := by
  have ha := abs_nonneg x
  rw [← sq_abs]
  rcases le_total |x| 1 with h | h
  · nlinarith [pow_nonneg ha 3, mul_le_mul h h ha zero_le_one]
  · nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg |x|)]

theorem Mset.fourier_isProb {v : ℝ} {ν : Measure ℝ} (hν : ν ∈ Mset v) : IsProbabilityMeasure ν := hν.1

theorem Mset.fourier_integrable_id {v : ℝ} {ν : Measure ℝ} (hν : ν ∈ Mset v) :
    Integrable (fun x : ℝ => x) ν := by
  have := hν.1
  refine Integrable.mono' ((integrable_const (1 : ℝ)).add hν.2.1)
    measurable_id.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  simpa [Real.norm_eq_abs] using fourier_abs_le_one_add_abs_pow_three x

theorem Mset.fourier_integrable_sq {v : ℝ} {ν : Measure ℝ} (hν : ν ∈ Mset v) :
    Integrable (fun x : ℝ => x ^ 2) ν := by
  have := hν.1
  refine Integrable.mono' ((integrable_const (1 : ℝ)).add hν.2.1)
    (by fun_prop) (Eventually.of_forall fun x => ?_)
  simpa [Real.norm_eq_abs, abs_pow, sq_abs] using fourier_sq_le_one_add_abs_pow_three x

theorem fourier_integral_fst_prod_prob (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (f : ℝ → ℝ) :
    ∫ p : ℝ × ℝ, f p.1 ∂(μ.prod ν) = ∫ x, f x ∂μ := by
  rw [integral_fun_fst]; simp

theorem fourier_integral_snd_prod_prob (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (f : ℝ → ℝ) :
    ∫ p : ℝ × ℝ, f p.2 ∂(μ.prod ν) = ∫ x, f x ∂ν := by
  rw [integral_fun_snd]; simp

theorem fourier_add_pow_three_le (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ 3 ≤ 4 * (a ^ 3 + b ^ 3) := by
  nlinarith [mul_nonneg (add_nonneg ha hb) (sq_nonneg (a - b))]

/-- `ℛ` maps `𝓜_v` to itself. -/
theorem renorm_mem_Mset {v : ℝ} {ν : Measure ℝ} (hν : ν ∈ Mset v) : renorm ν ∈ Mset v := by
  have := hν.1
  obtain ⟨_, h3, h1, h2⟩ := id hν
  have hi1 := Mset.fourier_integrable_id hν
  have hi2 := Mset.fourier_integrable_sq hν
  have hmeas := fourier_measurable_renorm_fun
  refine ⟨isProbabilityMeasure_renorm ν, ?_, ?_, ?_⟩
  · rw [renorm, integrable_map_measure (by fun_prop) hmeas.aemeasurable]
    refine Integrable.mono' (((h3.comp_fst ν).add (h3.comp_snd ν)).const_mul 4)
      (by fun_prop) (Eventually.of_forall fun p => ?_)
    simp only [Function.comp_apply, Real.norm_eq_abs, abs_pow, abs_abs]
    have hs : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < Real.sqrt 2), div_pow]
    calc |p.1 + p.2| ^ 3 / Real.sqrt 2 ^ 3 ≤ |p.1 + p.2| ^ 3 := by
          apply div_le_self (by positivity) (one_le_pow₀ hs)
      _ ≤ (|p.1| + |p.2|) ^ 3 := by
          gcongr; exact abs_add_le _ _
      _ ≤ 4 * (|p.1| ^ 3 + |p.2| ^ 3) := fourier_add_pow_three_le _ _ (abs_nonneg _) (abs_nonneg _)
  · rw [renorm, integral_map hmeas.aemeasurable (by fun_prop)]
    have e1 : ∫ p : ℝ × ℝ, p.1 ∂(ν.prod ν) = 0 := by
      rw [← h1]; exact fourier_integral_fst_prod_prob ν ν (fun x => x)
    have e2 : ∫ p : ℝ × ℝ, p.2 ∂(ν.prod ν) = 0 := by
      rw [← h1]; exact fourier_integral_snd_prod_prob ν ν (fun x => x)
    have j1 : Integrable (fun p : ℝ × ℝ => p.1) (ν.prod ν) := hi1.comp_fst ν
    have j2 : Integrable (fun p : ℝ × ℝ => p.2) (ν.prod ν) := hi1.comp_snd ν
    simp_rw [div_eq_mul_inv]
    rw [integral_mul_const, integral_add j1 j2, e1, e2]
    simp
  · rw [renorm, integral_map hmeas.aemeasurable (by fun_prop)]
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have : ∀ p : ℝ × ℝ, ((p.1 + p.2) / Real.sqrt 2) ^ 2 =
        (p.1 ^ 2 + p.2 ^ 2 + 2 * (p.1 * p.2)) / 2 := by
      intro p; rw [div_pow, hs2]; ring
    simp_rw [this]
    have j1 : Integrable (fun p : ℝ × ℝ => p.1 ^ 2) (ν.prod ν) := hi2.comp_fst ν
    have j2 : Integrable (fun p : ℝ × ℝ => p.2 ^ 2) (ν.prod ν) := hi2.comp_snd ν
    have j12 : Integrable (fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2) (ν.prod ν) := j1.add j2
    have j3 : Integrable (fun p : ℝ × ℝ => 2 * (p.1 * p.2)) (ν.prod ν) :=
      (hi1.mul_prod hi1).const_mul 2
    have e1 : ∫ p : ℝ × ℝ, p.1 ^ 2 ∂(ν.prod ν) = v := by
      rw [← h2]; exact fourier_integral_fst_prod_prob ν ν (fun x => x ^ 2)
    have e2 : ∫ p : ℝ × ℝ, p.2 ^ 2 ∂(ν.prod ν) = v := by
      rw [← h2]; exact fourier_integral_snd_prod_prob ν ν (fun x => x ^ 2)
    have e3 : ∫ p : ℝ × ℝ, p.1 * p.2 ∂(ν.prod ν) = 0 := by
      have := integral_prod_mul (μ := ν) (ν := ν) (fun x : ℝ => x) (fun x : ℝ => x)
      rw [h1, zero_mul] at this; exact this
    rw [integral_div, integral_add j12 j3, integral_add j1 j2, integral_const_mul, e1, e2, e3]
    ring

/-! ### The Taylor bound -/

theorem fourier_norm_cexp_mul_I_sub_one_sub_le {y : ℝ} (hy : 0 ≤ y) :
    ‖Complex.exp (y * Complex.I) - 1 - y * Complex.I‖ ≤ y ^ 2 / 2 := by
  have key := image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := y)
    (f := fun t : ℝ => Complex.exp (t * Complex.I) - 1 - t * Complex.I)
    (f' := fun t : ℝ => Complex.I * (Complex.exp (t * Complex.I) - 1))
    (B := fun t => t ^ 2 / 2) (B' := fun t => t) (by fun_prop) ?_ (by simp) ?_ ?_
  · exact key ⟨hy, le_rfl⟩
  · intro t _
    apply HasDerivAt.hasDerivWithinAt
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * Complex.I) Complex.I t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I
    have h2 := (h1.cexp).sub_const 1 |>.sub h1
    convert h2 using 1; ring
  · intro t
    convert (hasDerivAt_pow 2 t).div_const 2 using 1; ring
  · intro t ht
    rw [norm_mul, Complex.norm_I, one_mul, mul_comm]
    calc ‖Complex.exp (Complex.I * t) - 1‖ ≤ ‖t‖ := Real.norm_exp_I_mul_ofReal_sub_one_le
      _ = t := by rw [Real.norm_eq_abs, abs_of_nonneg ht.1]

set_option maxHeartbeats 800000 in
theorem fourier_norm_cexp_mul_I_taylor_two_le_of_nonneg {y : ℝ} (hy : 0 ≤ y) :
    ‖Complex.exp (y * Complex.I) - 1 - y * Complex.I + (y : ℂ) ^ 2 / 2‖ ≤ y ^ 3 / 6 := by
  have key := image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := y)
    (f := fun t : ℝ => Complex.exp (t * Complex.I) - 1 - t * Complex.I + (t : ℂ) ^ 2 / 2)
    (f' := fun t : ℝ => Complex.I * (Complex.exp (t * Complex.I) - 1 - t * Complex.I))
    (B := fun t => t ^ 3 / 6) (B' := fun t => t ^ 2 / 2) (by fun_prop) ?_ (by simp) ?_ ?_
  · exact key ⟨hy, le_rfl⟩
  · intro t _
    apply HasDerivAt.hasDerivWithinAt
    have h0 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * Complex.I) Complex.I t := by
      simpa using h0.mul_const Complex.I
    have h3 : HasDerivAt (fun t : ℝ => (t : ℂ) ^ 2 / 2) (t : ℂ) t := by
      convert (h0.pow 2).div_const 2 using 1; ring
    have h2 := ((h1.cexp).sub_const 1 |>.sub h1).add h3
    convert h2 using 1
    ring_nf; rw [Complex.I_sq]; ring
  · intro t
    convert (hasDerivAt_pow 3 t).div_const 6 using 1; ring
  · intro t ht
    rw [norm_mul, Complex.norm_I, one_mul]
    exact fourier_norm_cexp_mul_I_sub_one_sub_le ht.1

/-- The Taylor bound `|e^{iy} - 1 - iy + y²/2| ≤ |y|³/6`. -/
theorem fourier_norm_cexp_mul_I_taylor_two_le (y : ℝ) :
    ‖Complex.exp (y * Complex.I) - 1 - y * Complex.I + (y : ℂ) ^ 2 / 2‖ ≤ |y| ^ 3 / 6 := by
  rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg hy]; exact fourier_norm_cexp_mul_I_taylor_two_le_of_nonneg hy
  · have h := fourier_norm_cexp_mul_I_taylor_two_le_of_nonneg (neg_nonneg.mpr hy)
    rw [abs_of_nonpos hy]
    have : Complex.exp (y * Complex.I) - 1 - y * Complex.I + (y : ℂ) ^ 2 / 2 =
        (starRingEnd ℂ) (Complex.exp (((-y : ℝ) : ℂ) * Complex.I) - 1 - ((-y : ℝ) : ℂ) *
          Complex.I + ((-y : ℝ) : ℂ) ^ 2 / 2) := by
      simp only [map_add, map_sub, map_div₀, map_pow, map_mul, map_one, ← Complex.exp_conj,
        Complex.conj_ofReal, Complex.conj_I, map_ofNat]
      push_cast; ring_nf
    rw [this, Complex.norm_conj]
    exact h

/-! ### Lemma 4.9 -/

/-- The pointwise bound behind Lemma 4.9 (a). -/
theorem fourier_norm_charFun_sub_le {v : ℝ} {ν ν' : Measure ℝ} (hν : ν ∈ Mset v) (hν' : ν' ∈ Mset v)
    (s : ℝ) :
    ‖charFun ν s - charFun ν' s‖ ≤
      |s| ^ 3 / 6 * ((∫ x, |x| ^ 3 ∂ν) + ∫ x, |x| ^ 3 ∂ν') := by
  -- the Taylor remainder
  let g : ℝ → ℂ := fun x => Complex.exp ((s * x : ℝ) * Complex.I) - 1 - (s * x : ℝ) * Complex.I +
    ((s * x : ℝ) : ℂ) ^ 2 / 2
  have hg : ∀ μ : Measure ℝ, μ ∈ Mset v → ∫ x, g x ∂μ = charFun μ s - 1 + (s ^ 2 * v / 2 : ℝ) ∧
      ‖∫ x, g x ∂μ‖ ≤ |s| ^ 3 / 6 * ∫ x, |x| ^ 3 ∂μ := by
    intro μ hμ
    have := hμ.1
    have i1 := Mset.fourier_integrable_id hμ
    have i2 := Mset.fourier_integrable_sq hμ
    have ie : Integrable (fun x : ℝ => Complex.exp ((s * x : ℝ) * Complex.I)) μ := by
      refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (Eventually.of_forall fun x => ?_)
      rw [Complex.norm_exp_ofReal_mul_I]
    have i1' : Integrable (fun x : ℝ => ((s * x : ℝ) : ℂ) * Complex.I) μ :=
      ((i1.const_mul s).ofReal).mul_const _
    have i2' : Integrable (fun x : ℝ => ((s * x : ℝ) : ℂ) ^ 2 / 2) μ := by
      have : Integrable (fun x : ℝ => (((s ^ 2 / 2) * x ^ 2 : ℝ) : ℂ)) μ :=
        (i2.const_mul _).ofReal
      refine this.congr (Eventually.of_forall fun x => ?_)
      push_cast; ring
    have j0 : Integrable (fun x : ℝ => Complex.exp ((s * x : ℝ) * Complex.I) - 1) μ :=
      ie.sub (integrable_const _)
    have j1 : Integrable (fun x : ℝ => Complex.exp ((s * x : ℝ) * Complex.I) - 1 -
        ((s * x : ℝ) : ℂ) * Complex.I) μ := j0.sub i1'
    constructor
    · simp only [g]
      rw [integral_add j1 i2', integral_sub j0 i1', integral_sub ie (integrable_const _),
        charFun_apply_real]
      have e1 : ∫ x, ((s * x : ℝ) : ℂ) * Complex.I ∂μ = 0 := by
        rw [integral_mul_const, integral_complex_ofReal, integral_const_mul, hμ.2.2.1]; simp
      have e2 : ∫ x, ((s * x : ℝ) : ℂ) ^ 2 / 2 ∂μ = (((s ^ 2 * v / 2 : ℝ)) : ℂ) := by
        have : ∀ x : ℝ, ((s * x : ℝ) : ℂ) ^ 2 / 2 = (((s ^ 2 / 2) * x ^ 2 : ℝ) : ℂ) := by
          intro x; push_cast; ring
        simp_rw [this]
        rw [integral_complex_ofReal, integral_const_mul, hμ.2.2.2]; congr 1; ring
      rw [e1, e2]; simp [probReal_univ]
    · calc ‖∫ x, g x ∂μ‖ ≤ ∫ x, |s| ^ 3 / 6 * |x| ^ 3 ∂μ := by
            refine norm_integral_le_of_norm_le (hμ.2.1.const_mul _)
              (Eventually.of_forall fun x => ?_)
            have := fourier_norm_cexp_mul_I_taylor_two_le (s * x)
            rw [abs_mul, mul_pow] at this
            simpa [g, mul_div_right_comm] using this
        _ = |s| ^ 3 / 6 * ∫ x, |x| ^ 3 ∂μ := integral_const_mul _ _
  obtain ⟨a1, a2⟩ := hg ν hν
  obtain ⟨b1, b2⟩ := hg ν' hν'
  have : charFun ν s - charFun ν' s = (∫ x, g x ∂ν) - ∫ x, g x ∂ν' := by
    rw [a1, b1]; ring
  rw [this, mul_add]
  exact (norm_sub_le _ _).trans (add_le_add a2 b2)

/-- **Lemma 4.9 (a)**, including the finiteness of the supremum defining `d₃`. -/
theorem Lemma_4_9_a {v : ℝ} {ν ν' : Measure ℝ} (hν : ν ∈ Mset v) (hν' : ν' ∈ Mset v) :
    BddAbove (range fun s : {s : ℝ // s ≠ 0} =>
      ‖charFun ν s - charFun ν' s‖ / |(s : ℝ)| ^ 3) ∧
    d3 ν ν' ≤ ((∫ x, |x| ^ 3 ∂ν) + ∫ x, |x| ^ 3 ∂ν') / 6 := by
  have hb : ∀ s : {s : ℝ // s ≠ 0}, ‖charFun ν s - charFun ν' s‖ / |(s : ℝ)| ^ 3 ≤
      ((∫ x, |x| ^ 3 ∂ν) + ∫ x, |x| ^ 3 ∂ν') / 6 := by
    intro s
    have hs : 0 < |(s : ℝ)| ^ 3 := pow_pos (abs_pos.mpr s.2) 3
    rw [div_le_iff₀ hs]
    calc _ ≤ |(s : ℝ)| ^ 3 / 6 * ((∫ x, |x| ^ 3 ∂ν) + ∫ x, |x| ^ 3 ∂ν') :=
          fourier_norm_charFun_sub_le hν hν' s
      _ = _ := by ring
  have : Nonempty {s : ℝ // s ≠ 0} := ⟨⟨1, one_ne_zero⟩⟩
  exact ⟨⟨_, forall_mem_range.mpr hb⟩, ciSup_le hb⟩

theorem fourier_d3_nonneg (ν ν' : Measure ℝ) : 0 ≤ d3 ν ν' :=
  Real.iSup_nonneg fun _ => by positivity

theorem fourier_norm_charFun_sub_le_d3 {v : ℝ} {ν ν' : Measure ℝ} (hν : ν ∈ Mset v) (hν' : ν' ∈ Mset v)
    (s : ℝ) : ‖charFun ν s - charFun ν' s‖ ≤ d3 ν ν' * |s| ^ 3 := by
  rcases eq_or_ne s 0 with rfl | hs
  · have := hν.1; have := hν'.1
    simp
  · have hpos : 0 < |s| ^ 3 := pow_pos (abs_pos.mpr hs) 3
    rw [← div_le_iff₀ hpos]
    exact le_ciSup (f := fun s : {s : ℝ // s ≠ 0} =>
      ‖charFun ν s - charFun ν' s‖ / |(s : ℝ)| ^ 3) (Lemma_4_9_a hν hν').1 ⟨s, hs⟩

/-- **Lemma 4.9 (b)**. -/
theorem Lemma_4_9_b {v : ℝ} {ν ν' : Measure ℝ} (hν : ν ∈ Mset v) (hν' : ν' ∈ Mset v) :
    d3 (renorm ν) (renorm ν') ≤ d3 ν ν' / Real.sqrt 2 := by
  have := hν.1; have := hν'.1
  have : Nonempty {s : ℝ // s ≠ 0} := ⟨⟨1, one_ne_zero⟩⟩
  refine ciSup_le fun s => ?_
  have hs : 0 < |(s : ℝ)| ^ 3 := pow_pos (abs_pos.mpr s.2) 3
  have h2 : 0 < Real.sqrt 2 := by positivity
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [div_le_iff₀ hs, charFun_renorm, charFun_renorm]
  set a := charFun ν ((s : ℝ) / Real.sqrt 2)
  set b := charFun ν' ((s : ℝ) / Real.sqrt 2)
  have ha : ‖a‖ ≤ 1 := norm_charFun_le_one _
  have hb : ‖b‖ ≤ 1 := norm_charFun_le_one _
  have hab := fourier_norm_charFun_sub_le_d3 hν hν' ((s : ℝ) / Real.sqrt 2)
  have hd := fourier_d3_nonneg ν ν'
  calc ‖a ^ 2 - b ^ 2‖ = ‖a - b‖ * ‖a + b‖ := by
        rw [← norm_mul]; congr 1; ring
    _ ≤ (d3 ν ν' * |(s : ℝ) / Real.sqrt 2| ^ 3) * 2 := by
        gcongr
        calc ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le _ _
          _ ≤ 2 := by linarith
    _ = d3 ν ν' / Real.sqrt 2 * |(s : ℝ)| ^ 3 := by
        rw [abs_div, abs_of_pos h2, div_pow]
        field_simp
        rw [hs2]

/-- **Lemma 4.9 (c)**. -/
theorem Lemma_4_9_c {v : ℝ} {ν ν' : Measure ℝ} (hν : ν ∈ Mset v) (hν' : ν' ∈ Mset v)
    (h : d3 ν ν' = 0) : ν = ν' := by
  have := hν.1; have := hν'.1
  refine Measure.ext_of_charFun (funext fun s => ?_)
  have := fourier_norm_charFun_sub_le_d3 hν hν' s
  rw [h, zero_mul] at this
  exact sub_eq_zero.mp (norm_le_zero_iff.mp this)

/-- **Lemma 4.9 (d)**. -/
theorem Lemma_4_9_d {v : ℝ} (hv : 0 ≤ v) :
    (gaussianReal 0 v.toNNReal : Measure ℝ) ∈ Mset v ∧
    renorm (gaussianReal 0 v.toNNReal) = gaussianReal 0 v.toNNReal := by
  refine ⟨⟨inferInstance, ?_, ?_, ?_⟩, ?_⟩
  · have := (memLp_id_gaussianReal (μ := 0) (v := v.toNNReal) 3).integrable_norm_pow
      (by norm_num)
    simpa [Real.norm_eq_abs] using this
  · exact integral_id_gaussianReal
  · have hvar := variance_id_gaussianReal (μ := 0) (v := v.toNNReal)
    rw [variance_eq_integral measurable_id.aemeasurable] at hvar
    simpa [integral_id_gaussianReal, Real.coe_toNNReal _ hv] using hvar
  · have := isProbabilityMeasure_renorm (gaussianReal 0 v.toNNReal)
    refine Measure.ext_of_charFun (funext fun s => ?_)
    rw [charFun_renorm, charFun_gaussianReal, charFun_gaussianReal, ← Complex.exp_nat_mul]
    congr 1
    have hs2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; simp
    push_cast
    field_simp
    rw [hs2]; ring

end RenormalisationCLT
