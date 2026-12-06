import RenormalisationCLT.Pesin.Charts.LyapunovNorm

/-!
# Lyapunov norms: finiteness, tempered comparison, packaged statement

Continuation of `Charts/LyapunovNorm.lean`.

* `lyapSq_lt_top` : the Lyapunov norm is finite at a point where the Oseledets growth bounds
  hold (`‖A^{-n} P v‖ ≤ C e^{-(λ-ε/2)n}`, `‖Aⁿ (v − P v)‖ ≤ C e^{εn/2}`).
* `kSq_le_of_forall`, `kFun_le_of_kSq_le`, `abs_log_kFun_sub_le` : one-step distortion of the
  comparison function `kFun = kSq.toReal + 1`, with the log-coboundary bound
  `|log kFun(Tx) − log kFun(x)| ≤ logBound x ∈ L¹`.
* `exists_lyapunov_norm` : **main theorem** — for the Lyapunov norm with rates `a = λ − ε`,
  `b = ε` there is a measurable `K ≥ 1` with `K(T^{±1}x) ≤ e^ε K(x)` everywhere, and, a.e.,
  `‖·‖'_x` is finite, `‖v‖ ≤ √2 ‖v‖'_x ≤ √2 K(x) ‖v‖`, `‖A v‖'_{Tx} ≥ e^{λ-ε}‖v‖'_x` on `E^u` and
  `‖A v‖'_{Tx} ≤ e^{ε}‖v‖'_x` on `E^{cs}`.
-/

open MeasureTheory Filter Topology Matrix ErgodicTheory
open scoped ENNReal Matrix.Norms.L2Operator

noncomputable section

set_option linter.unusedSectionVars false

namespace RenormalisationCLT.PesinCharts

variable {X : Type*} [MeasurableSpace X] {d : ℕ}
  {A P : X → Matrix (Fin d) (Fin d) ℝ} {T : X ≃ᵐ X}

/-! ### Real-valued consequences -/

/-- Generic transfer: `s ≤ c² t` with `t < ∞` gives `√s ≤ c √t`. -/
theorem sqrt_toReal_le_of_le {s t : ℝ≥0∞} {c : ℝ} (hc : 0 ≤ c) (ht : t ≠ ⊤)
    (h : s ≤ ENNReal.ofReal (c ^ 2) * t) : Real.sqrt s.toReal ≤ c * Real.sqrt t.toReal := by
  have h1 : s.toReal ≤ c ^ 2 * t.toReal := by
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ht) h
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _)] at this
  calc Real.sqrt s.toReal ≤ Real.sqrt (c ^ 2 * t.toReal) := Real.sqrt_le_sqrt h1
    _ = c * Real.sqrt t.toReal := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc]

theorem sqrt_toReal_ofReal_sq {r : ℝ} (hr : 0 ≤ r) : Real.sqrt (ENNReal.ofReal (r ^ 2)).toReal = r := by
  rw [ENNReal.toReal_ofReal (sq_nonneg _), Real.sqrt_sq hr]

theorem exp_two_mul_eq_sq (t : ℝ) : Real.exp (2 * t) = Real.exp t ^ 2 := by
  rw [sq, ← Real.exp_add]; ring_nf

/-! ### Finiteness -/

private theorem term_bound {w C r ε : ℝ} (hw : w = 2 * (r - ε)) {y : ℝ} (n : ℕ)
    (hy : y ≤ C * Real.exp (-((r - ε / 2) * n))) (hy0 : 0 ≤ y) :
    Real.exp (w * n) * y ^ 2 ≤ C ^ 2 * Real.exp (-(ε * n)) := by
  have h1 : y ^ 2 ≤ (C * Real.exp (-((r - ε / 2) * n))) ^ 2 := pow_le_pow_left₀ hy0 hy 2
  calc Real.exp (w * n) * y ^ 2 ≤ Real.exp (w * n) * (C * Real.exp (-((r - ε / 2) * n))) ^ 2 :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    _ = C ^ 2 * (Real.exp (w * n) * Real.exp (2 * (-((r - ε / 2) * n)))) := by
        rw [exp_two_mul_eq_sq]; ring
    _ = C ^ 2 * Real.exp (-(ε * n)) := by
        rw [← Real.exp_add, hw]; congr 2; ring

private theorem term_bound' {C ε : ℝ} {y : ℝ} (n : ℕ)
    (hy : y ≤ C * Real.exp (ε / 2 * n)) (hy0 : 0 ≤ y) :
    Real.exp (-(2 * ε * n)) * y ^ 2 ≤ C ^ 2 * Real.exp (-(ε * n)) := by
  have h1 : y ^ 2 ≤ (C * Real.exp (ε / 2 * n)) ^ 2 := pow_le_pow_left₀ hy0 hy 2
  calc Real.exp (-(2 * ε * n)) * y ^ 2 ≤ Real.exp (-(2 * ε * n)) * (C * Real.exp (ε / 2 * n)) ^ 2 :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    _ = C ^ 2 * (Real.exp (-(2 * ε * n)) * Real.exp (2 * (ε / 2 * n))) := by
        rw [exp_two_mul_eq_sq]; ring
    _ = C ^ 2 * Real.exp (-(ε * n)) := by
        rw [← Real.exp_add]; congr 2; ring

/-- **Finiteness of the Lyapunov norm** at a point satisfying the Oseledets growth bounds
(with `δ = ε/2`). -/
theorem lyapSq_lt_top {lam ε : ℝ} (hε : 0 < ε) {x : X}
    (hu : ∀ v, ∃ C, ∀ n : ℕ, ‖act (bwdIt A T n x) (act (P x) v)‖ ≤
      C * Real.exp (-((lam - ε / 2) * n)))
    (hcs : ∀ v, ∃ C, ∀ n : ℕ, ‖act (fwdIt A T n x) (v - act (P x) v)‖ ≤
      C * Real.exp (ε / 2 * n))
    (v : EuclideanSpace ℝ (Fin d)) : lyapSq A P T (lam - ε) ε x v < ⊤ := by
  rw [lyapSq_eq]
  obtain ⟨C, hC⟩ := hu v
  obtain ⟨C', hC'⟩ := hcs v
  refine ENNReal.add_lt_top.2 ⟨?_, ?_⟩
  · exact wsum_lt_top (sq_nonneg C) hε fun n =>
      term_bound rfl n (hC n) (norm_nonneg _)
  · exact wsum_lt_top (sq_nonneg C') hε fun n =>
      term_bound' n (hC' n) (norm_nonneg _)

/-! ### The comparison function and its one-step distortion -/

theorem kSq_le_of_forall {a b : ℝ} {x y : X} {c : ℝ} (hc : 0 ≤ c) (B : Matrix (Fin d) (Fin d) ℝ)
    (hB : ∀ v, lyapSq A P T a b y v ≤ ENNReal.ofReal c * lyapSq A P T a b x (act B v)) :
    kSq A P T a b y ≤ ENNReal.ofReal (d * c * ‖B‖ ^ 2) * kSq A P T a b x := by
  have hj : ∀ j : Fin d, lyapSq A P T a b y (EuclideanSpace.single j 1) ≤
      ENNReal.ofReal c * (ENNReal.ofReal (‖B‖ ^ 2) * kSq A P T a b x) := by
    intro j
    refine (hB _).trans (mul_le_mul_right ?_ _)
    refine (lyapSq_le_kSq a b x _).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
    have := norm_act_sq_le B (EuclideanSpace.single j (1 : ℝ))
    simpa using this
  calc kSq A P T a b y ≤ ∑ _j : Fin d, ENNReal.ofReal c * (ENNReal.ofReal (‖B‖ ^ 2) * kSq A P T a b x) :=
        Finset.sum_le_sum fun j _ => hj j
    _ = ENNReal.ofReal (d * c * ‖B‖ ^ 2) * kSq A P T a b x := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_natCast]
        ring

/-- `kSq (T x) ≤ d (‖A‖² + e^{2a} + e^{2b}) ‖A⁻¹‖² kSq x`. -/
theorem kSq_apply_le {a b : ℝ} {x : X} (hA : (A x).det ≠ 0) (hc : A x * P x = P (T x) * A x) :
    kSq A P T a b (T x) ≤
      ENNReal.ofReal (d * (‖A x‖ ^ 2 + Real.exp (2 * a) + Real.exp (2 * b)) * ‖(A x)⁻¹‖ ^ 2) *
        kSq A P T a b x :=
  kSq_le_of_forall (by positivity) _ fun v => by
    have := lyapSq_apply_le (T := T) (a := a) (b := b) hA hc (act (A x)⁻¹ v)
    rwa [act_act_inv hA] at this

/-- `kSq x ≤ d (e^{-2a} + ‖A⁻¹‖² + e^{-2b}) ‖A‖² kSq (T x)`. -/
theorem kSq_le_apply {a b : ℝ} {x : X} (hA : (A x).det ≠ 0) (hc : A x * P x = P (T x) * A x) :
    kSq A P T a b x ≤
      ENNReal.ofReal (d * (Real.exp (-(2 * a)) + ‖(A x)⁻¹‖ ^ 2 + Real.exp (-(2 * b))) * ‖A x‖ ^ 2) *
        kSq A P T a b (T x) :=
  kSq_le_of_forall (by positivity) _ fun v => lyapSq_le_apply hA hc v

/-- The real comparison function `kFun x = kSq x + 1 ≥ 1` (squared scale). -/
def kFun (A P : X → Matrix (Fin d) (Fin d) ℝ) (T : X ≃ᵐ X) (a b : ℝ) (x : X) : ℝ :=
  (kSq A P T a b x).toReal + 1

theorem measurable_kFun (hAm : Measurable A) (hPm : Measurable P) (a b : ℝ) :
    Measurable (kFun A P T a b) :=
  (measurable_kSq hAm hPm a b).ennreal_toReal.add_const 1

theorem one_le_kFun (a b : ℝ) (x : X) : 1 ≤ kFun A P T a b x :=
  le_add_of_nonneg_left ENNReal.toReal_nonneg

theorem kSq_le_ofReal_kFun {a b : ℝ} {x : X} (h : kSq A P T a b x ≠ ⊤) :
    kSq A P T a b x ≤ ENNReal.ofReal (kFun A P T a b x) := by
  rw [← ENNReal.ofReal_toReal h]
  exact ENNReal.ofReal_le_ofReal (by unfold kFun; linarith)

theorem kFun_le_of_kSq_le {a b : ℝ} {x y : X} {c C : ℝ} (hcC : c ≤ C) (hC : 1 ≤ C)
    (hx : kSq A P T a b x ≠ ⊤) (h : kSq A P T a b y ≤ ENNReal.ofReal c * kSq A P T a b x) :
    kFun A P T a b y ≤ C * kFun A P T a b x := by
  have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hx) h
  rw [ENNReal.toReal_mul] at h1
  have h2 : (ENNReal.ofReal c).toReal ≤ C := by
    rcases le_total 0 c with hc | hc
    · rw [ENNReal.toReal_ofReal hc]; exact hcC
    · rw [ENNReal.ofReal_of_nonpos hc]; simp; linarith
  have h3 : 0 ≤ (kSq A P T a b x).toReal := ENNReal.toReal_nonneg
  unfold kFun
  nlinarith [mul_le_mul_of_nonneg_right h2 h3]

theorem log_max_one_eq_posLog {t : ℝ} (ht : 0 ≤ t) : Real.log (max 1 t) = Real.posLog t := by
  rw [Real.posLog_def]
  simp only [Pi.sup_apply, Pi.zero_apply]
  rcases le_total 1 t with h | h
  · rw [max_eq_right h, max_eq_right (Real.log_nonneg h)]
  · rw [max_eq_left h, Real.log_one, max_eq_left (Real.log_nonpos ht h)]

/-- The constant part of the log-distortion bound. -/
def distConst (d : ℕ) (a b : ℝ) : ℝ :=
  (d + 1) * (1 + Real.exp (2 * a) + Real.exp (2 * b) + Real.exp (-(2 * a)) + Real.exp (-(2 * b)))

theorem one_le_distConst (d : ℕ) (a b : ℝ) : 1 ≤ distConst d a b := by
  unfold distConst
  have : (1 : ℝ) ≤ d + 1 := by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  have h2 : (1 : ℝ) ≤ 1 + Real.exp (2 * a) + Real.exp (2 * b) + Real.exp (-(2 * a)) +
      Real.exp (-(2 * b)) := by
    linarith [Real.exp_pos (2 * a), Real.exp_pos (2 * b), Real.exp_pos (-(2 * a)),
      Real.exp_pos (-(2 * b))]
  nlinarith

/-- The integrable log-distortion bound
`log (distConst) + 2 log⁺‖A x‖ + 2 log⁺‖A(x)⁻¹‖`. -/
def logBound (A : X → Matrix (Fin d) (Fin d) ℝ) (a b : ℝ) (x : X) : ℝ :=
  Real.log (distConst d a b) + 2 * Real.posLog ‖A x‖ + 2 * Real.posLog ‖(A x)⁻¹‖

theorem integrable_logBound {μ : Measure X} [IsFiniteMeasure μ] (hint : IntegrableLogNorm A μ)
    (hint' : IntegrableLogNorm (fun x => (A x)⁻¹) μ) (a b : ℝ) :
    Integrable (logBound A a b) μ :=
  ((integrable_const _).add (Integrable.const_mul hint 2)).add (Integrable.const_mul hint' 2)

/-- **One-step log-distortion of the comparison function.** -/
theorem abs_log_kFun_sub_le {a b : ℝ} {x : X} (hA : (A x).det ≠ 0)
    (hc : A x * P x = P (T x) * A x) (hx : kSq A P T a b x ≠ ⊤)
    (hTx : kSq A P T a b (T x) ≠ ⊤) :
    |Real.log (kFun A P T a b (T x)) - Real.log (kFun A P T a b x)| ≤ logBound A a b x := by
  set L := max 1 ‖A x‖
  set L' := max 1 ‖(A x)⁻¹‖
  set C := distConst d a b * L ^ 2 * L' ^ 2
  have hL : 1 ≤ L := le_max_left _ _
  have hL' : 1 ≤ L' := le_max_left _ _
  have hAL : ‖A x‖ ≤ L := le_max_right _ _
  have hAL' : ‖(A x)⁻¹‖ ≤ L' := le_max_right _ _
  have hD := one_le_distConst d a b
  have hL2 : 1 ≤ L ^ 2 := one_le_pow₀ hL
  have hL'2 : 1 ≤ L' ^ 2 := one_le_pow₀ hL'
  have hC1 : 1 ≤ C := by
    have := mul_le_mul hD hL2 zero_le_one (by positivity)
    have := mul_le_mul this hL'2 zero_le_one (by positivity)
    simpa [C] using this
  have hC0 : 0 < C := by linarith
  have e1 := Real.exp_pos (2 * a)
  have e2 := Real.exp_pos (2 * b)
  have e3 := Real.exp_pos (-(2 * a))
  have e4 := Real.exp_pos (-(2 * b))
  have hdn : (d : ℝ) ≤ d + 1 := by linarith
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hA2 : ‖A x‖ ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hAL 2
  have hA2' : ‖(A x)⁻¹‖ ^ 2 ≤ L' ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hAL' 2
  set E := 1 + Real.exp (2 * a) + Real.exp (2 * b) + Real.exp (-(2 * a)) + Real.exp (-(2 * b))
  have hDE : distConst d a b = (d + 1) * E := rfl
  -- forward constant
  have hc1 : (d : ℝ) * (‖A x‖ ^ 2 + Real.exp (2 * a) + Real.exp (2 * b)) * ‖(A x)⁻¹‖ ^ 2 ≤ C := by
    have h1 : ‖A x‖ ^ 2 + Real.exp (2 * a) + Real.exp (2 * b) ≤ L ^ 2 * E := by
      have : Real.exp (2 * a) + Real.exp (2 * b) ≤ L ^ 2 * (Real.exp (2 * a) + Real.exp (2 * b)) :=
        le_mul_of_one_le_left (by positivity) hL2
      nlinarith
    calc (d : ℝ) * (‖A x‖ ^ 2 + Real.exp (2 * a) + Real.exp (2 * b)) * ‖(A x)⁻¹‖ ^ 2
        ≤ (d + 1) * (L ^ 2 * E) * L' ^ 2 := by gcongr
      _ = C := by simp only [C, hDE]; ring
  have hc2 : (d : ℝ) * (Real.exp (-(2 * a)) + ‖(A x)⁻¹‖ ^ 2 + Real.exp (-(2 * b))) * ‖A x‖ ^ 2 ≤ C := by
    have h1 : Real.exp (-(2 * a)) + ‖(A x)⁻¹‖ ^ 2 + Real.exp (-(2 * b)) ≤ L' ^ 2 * E := by
      have : Real.exp (-(2 * a)) + Real.exp (-(2 * b)) ≤
          L' ^ 2 * (Real.exp (-(2 * a)) + Real.exp (-(2 * b))) :=
        le_mul_of_one_le_left (by positivity) hL'2
      nlinarith
    calc (d : ℝ) * (Real.exp (-(2 * a)) + ‖(A x)⁻¹‖ ^ 2 + Real.exp (-(2 * b))) * ‖A x‖ ^ 2
        ≤ (d + 1) * (L' ^ 2 * E) * L ^ 2 := by gcongr
      _ = C := by simp only [C, hDE]; ring
  have hf1 := kFun_le_of_kSq_le hc1 hC1 hx (kSq_apply_le (a := a) (b := b) hA hc)
  have hf2 := kFun_le_of_kSq_le hc2 hC1 hTx (kSq_le_apply (a := a) (b := b) hA hc)
  have hk0 : 0 < kFun A P T a b x := one_pos.trans_le (one_le_kFun a b x)
  have hk0' : 0 < kFun A P T a b (T x) := one_pos.trans_le (one_le_kFun a b (T x))
  have hlogC : Real.log C = logBound A a b x := by
    simp only [C, logBound]
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, log_max_one_eq_posLog (norm_nonneg _),
      log_max_one_eq_posLog (norm_nonneg _)]
    push_cast; ring
  rw [← hlogC, abs_sub_le_iff]
  constructor
  · have := Real.log_le_log hk0' hf1
    rw [Real.log_mul hC0.ne' hk0.ne'] at this
    linarith
  · have := Real.log_le_log hk0 hf2
    rw [Real.log_mul hC0.ne' hk0'.ne'] at this
    linarith

/-! ### The packaged statement -/

/-- **Lyapunov norms and tempering** (Barreira–Pesin Thm 3.5.5 / 7.x, Katok–Hasselblatt S.2,
matrix-cocycle form).

Let `T : X ≃ᵐ X` be ergodic for the probability `μ`, `A` a measurable everywhere-invertible
cocycle generator with `log⁺‖A^{±1}‖ ∈ L¹`, and `P` a measurable field of projections, equivariant
a.e. (`A x * P x = P (T x) * A x`), such that a.e. the vectors of `E^u(x) = range P x` contract
under `A^{-n}` at rate `λ` and the vectors of `E^{cs}(x) = ker P x` grow at most
subexponentially under `Aⁿ` (up to every `δ > 0`).  Then for `ε > 0`, with the Lyapunov norm
`‖·‖'_x = lyapNorm A P T (λ - ε) ε x`, there is a measurable tempered `K ≥ 1`
(`K(T^{±1}x) ≤ e^{ε} K(x)` everywhere) such that for a.e. `x` and all `v`:
* `‖v‖'_x < ∞` (`lyapSq … ≠ ⊤`);
* `‖v‖ ≤ √2 ‖v‖'_x` and `‖v‖'_x ≤ K(x)‖v‖`;
* `e^{λ-ε} ‖v‖'_x ≤ ‖A x v‖'_{Tx}` for `v ∈ E^u(x)`;
* `‖A x v‖'_{Tx} ≤ e^{ε} ‖v‖'_x` for `v ∈ E^{cs}(x)`. -/
theorem exists_lyapunov_norm {μ : Measure X} [IsProbabilityMeasure μ] (hT : Ergodic T μ)
    (hA : ∀ x, (A x).det ≠ 0) (hAm : Measurable A) (hPm : Measurable P)
    (hint : IntegrableLogNorm A μ) (hint' : IntegrableLogNorm (fun x => (A x)⁻¹) μ)
    {lam ε : ℝ} (hε : 0 < ε)
    (hcomm : ∀ᵐ x ∂μ, A x * P x = P (T x) * A x)
    (hu : ∀ᵐ x ∂μ, ∀ v, ∀ δ > 0, ∃ C, ∀ n : ℕ,
      ‖act (bwdIt A T n x) (act (P x) v)‖ ≤ C * Real.exp (-((lam - δ) * n)))
    (hcs : ∀ᵐ x ∂μ, ∀ v, ∀ δ > 0, ∃ C, ∀ n : ℕ,
      ‖act (fwdIt A T n x) (v - act (P x) v)‖ ≤ C * Real.exp (δ * n)) :
    ∃ K : X → ℝ, Measurable K ∧ (∀ x, 1 ≤ K x) ∧
      (∀ x, K (T x) ≤ Real.exp ε * K x) ∧ (∀ x, K (T.symm x) ≤ Real.exp ε * K x) ∧
      ∀ᵐ x ∂μ,
        (∀ v, lyapSq A P T (lam - ε) ε x v ≠ ⊤) ∧
        (∀ v, ‖v‖ ≤ Real.sqrt 2 * lyapNorm A P T (lam - ε) ε x v) ∧
        (∀ v, lyapNorm A P T (lam - ε) ε x v ≤ K x * ‖v‖) ∧
        (∀ v, act (P x) v = v → Real.exp (lam - ε) * lyapNorm A P T (lam - ε) ε x v ≤
          lyapNorm A P T (lam - ε) ε (T x) (act (A x) v)) ∧
        (∀ v, act (P x) v = 0 →
          lyapNorm A P T (lam - ε) ε (T x) (act (A x) v) ≤
            Real.exp ε * lyapNorm A P T (lam - ε) ε x v) := by
  set a := lam - ε
  have hmp : MeasurePreserving T μ μ := hT.toMeasurePreserving
  -- the good set: equivariance and finiteness
  have hgood : ∀ᵐ x ∂μ, A x * P x = P (T x) * A x ∧ ∀ v, lyapSq A P T a ε x v ≠ ⊤ := by
    filter_upwards [hcomm, hu, hcs] with x hc hux hcsx
    refine ⟨hc, fun v => (lyapSq_lt_top hε (fun v => hux v (ε / 2) (by positivity))
      (fun v => hcsx v (ε / 2) (by positivity)) v).ne⟩
  have hgood2 : ∀ᵐ x ∂μ, (A x * P x = P (T x) * A x ∧ ∀ v, lyapSq A P T a ε x v ≠ ⊤) ∧
      (∀ v, lyapSq A P T a ε (T x) v ≠ ⊤) := by
    filter_upwards [hgood, hmp.quasiMeasurePreserving.ae hgood] with x hx hTx
    exact ⟨hx, hTx.2⟩
  have hkSq : ∀ {y : X}, (∀ v, lyapSq A P T a ε y v ≠ ⊤) → kSq A P T a ε y ≠ ⊤ :=
    fun h => ENNReal.sum_ne_top.2 fun j _ => h _
  -- tempering kernel for `kFun`, at rate `2ε`
  obtain ⟨K', hK'm, hK'1, hK'T, hK'S, -, hK'f⟩ :=
    exists_tempered_kernel_of_abs_log_sub_le hT (measurable_kFun (T := T) hAm hPm a ε)
      (integrable_logBound hint hint' a ε)
      (by
        filter_upwards [hgood2] with x hx
        exact abs_log_kFun_sub_le (hA x) hx.1.1 (hkSq hx.1.2) (hkSq hx.2))
      (by positivity : (0 : ℝ) < 2 * ε)
  have hsq : ∀ y, Real.sqrt (Real.exp (2 * ε) * K' y) = Real.exp ε * Real.sqrt (K' y) := by
    intro y
    rw [exp_two_mul_eq_sq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.exp_pos _).le]
  refine ⟨fun x => Real.sqrt (K' x), hK'm.sqrt, fun x => ?_, fun x => ?_, fun x => ?_, ?_⟩
  · rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (hK'1 x)
  · rw [← hsq]; exact Real.sqrt_le_sqrt (hK'T x)
  · rw [← hsq]; exact Real.sqrt_le_sqrt (hK'S x)
  filter_upwards [hgood2, hK'f] with x ⟨⟨hc, hfin⟩, hfinT⟩ hKx
  refine ⟨hfin, fun v => ?_, fun v => ?_, fun v hv => ?_, fun v hv => ?_⟩
  · -- lower comparison
    have h := sqrt_toReal_le_of_le (s := ENNReal.ofReal (‖v‖ ^ 2)) (Real.sqrt_nonneg 2) (hfin v)
      (by
        rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
        exact ofReal_norm_sq_le_two_mul_lyapSq a ε x v)
    rwa [sqrt_toReal_ofReal_sq (norm_nonneg _)] at h
  · -- upper comparison
    have h := sqrt_toReal_le_of_le (s := lyapSq A P T a ε x v) (t := ENNReal.ofReal (‖v‖ ^ 2))
      (Real.sqrt_nonneg (K' x)) ENNReal.ofReal_ne_top
      (by
        rw [Real.sq_sqrt (zero_le_one.trans (hK'1 x)), mul_comm]
        refine (lyapSq_le_kSq a ε x v).trans (mul_le_mul_right ?_ _)
        exact (kSq_le_ofReal_kFun (hkSq hfin)).trans (ENNReal.ofReal_le_ofReal hKx))
    rwa [sqrt_toReal_ofReal_sq (norm_nonneg _)] at h
  · -- expansion on `E^u`
    have hexp := lyapSq_expand (T := T) (a := a) (b := ε) (hA x) hc hv
    have h := sqrt_toReal_le_of_le (s := lyapSq A P T a ε x v)
      (t := lyapSq A P T a ε (T x) (act (A x) v)) (Real.exp_pos (-a)).le (hfinT _)
      (by
        rw [← exp_two_mul_eq_sq]
        calc lyapSq A P T a ε x v
            = ENNReal.ofReal (Real.exp (2 * -a)) *
                (ENNReal.ofReal (Real.exp (2 * a)) * lyapSq A P T a ε x v) := by
              rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
              simp
          _ ≤ _ := mul_le_mul_right hexp _)
    have h2 := mul_le_mul_of_nonneg_left h (Real.exp_pos a).le
    rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at h2
  · -- slow growth on `E^{cs}`
    have hcon := lyapSq_contract (T := T) (a := a) (b := ε) hc hv
    have h := sqrt_toReal_le_of_le (s := lyapSq A P T a ε (T x) (act (A x) v))
      (t := lyapSq A P T a ε x v) (Real.exp_pos ε).le (hfin _)
      (by rw [← exp_two_mul_eq_sq]; exact hcon)
    exact h

end RenormalisationCLT.PesinCharts
