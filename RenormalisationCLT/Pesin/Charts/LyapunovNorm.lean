import RenormalisationCLT.Pesin.Charts.TemperingKernel

/-!
# Lyapunov (adapted) norms for a split linear cocycle

Setting (the matrix-cocycle formulation of `ErgodicTheory`): `T : X ≃ᵐ X`, a cocycle generator
`A : X → Matrix (Fin d) (Fin d) ℝ` with `det (A x) ≠ 0`, acting on `V = EuclideanSpace ℝ (Fin d)`,
and a field of (oblique) projections `P : X → Matrix` onto `E^u(x)` along `E^{cs}(x)`, equivariant
in the sense `A x * P x = P (T x) * A x`.  Forward and backward iterates are
`fwdIt n x = A⁽ⁿ⁾(x) = cocycle A T n x : V_x → V_{Tⁿx}` and
`bwdIt n x = (A⁽ⁿ⁾(T⁻ⁿx))⁻¹ : V_x → V_{T⁻ⁿx}`.

For rates `a` (on `E^u`, typically `a = λ − ε`) and `b` (on `E^{cs}`, typically `b = ε`) we put
(all sums in `ℝ≥0∞`, so they are defined everywhere)

* `uSq a x v  = ∑ₙ e^{2an} ‖A^{-n}_x v‖²`,
* `csSq b x v = ∑ₙ e^{-2bn} ‖Aⁿ_x v‖²`,
* `lyapSq x v = uSq a x (P x v) + csSq b x (v − P x v)`, `lyapNorm x v = √(lyapSq x v)`.

Main results:

* `uSq_apply`, `csSq_eq` : the exact one-step recursions; hence
  `lyapSq_expand` (`e^{2a} ‖v‖'²_x ≤ ‖A v‖'²_{Tx}` on `E^u`) and
  `lyapSq_contract` (`‖A v‖'²_{Tx} ≤ e^{2b} ‖v‖'²_x` on `E^{cs}`) — everywhere, no growth
  hypothesis needed, only equivariance at `x`;
* `lyapSq_lt_top` : finiteness from the Oseledets growth bounds;
* `ofReal_norm_sq_le_two_mul_lyapSq` : `‖v‖² ≤ 2‖v‖'²` (everywhere);
* `lyapSq_le_kSq` : `‖v‖'²_x ≤ ‖v‖² · kSq x` with the measurable `kSq x = ∑ⱼ ‖eⱼ‖'²_x`;
* `kSq_apply_le`, `kSq_le_apply` : one-step distortion of `kSq` by `‖A^{±1}‖`;
* `abs_log_kFun_sub_le` : the log-coboundary bound feeding the tempering kernel lemma.

The packaged statement (with the tempering kernel) is `exists_lyapunov_norm` in
`Charts/LyapunovPackage.lean`.

Reference: Barreira–Pesin, *Nonuniform hyperbolicity*, §3.5 and §7.x;
Katok–Hasselblatt, Supplement S.2.
-/

open MeasureTheory Filter Topology Matrix ErgodicTheory
open scoped ENNReal Matrix.Norms.L2Operator

noncomputable section

set_option linter.unusedSectionVars false

namespace RenormalisationCLT.PesinCharts

variable {X : Type*} {d : ℕ}

/-! ### Matrix action on Euclidean space -/

/-- The action of a matrix on `EuclideanSpace ℝ (Fin d)`. -/
abbrev act (M : Matrix (Fin d) (Fin d) ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) M v

theorem act_mul (M N : Matrix (Fin d) (Fin d) ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    act (M * N) v = act M (act N v) := by simp [act, map_mul]

@[simp] theorem act_one (v : EuclideanSpace ℝ (Fin d)) : act 1 v = v := by simp [act]

@[simp] theorem act_zero (M : Matrix (Fin d) (Fin d) ℝ) : act M 0 = 0 := map_zero _

theorem act_sub (M : Matrix (Fin d) (Fin d) ℝ) (v w : EuclideanSpace ℝ (Fin d)) :
    act M (v - w) = act M v - act M w := map_sub _ _ _

theorem act_sub_left (M N : Matrix (Fin d) (Fin d) ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    act (M - N) v = act M v - act N v := by simp [act, map_sub]

theorem norm_act_le (M : Matrix (Fin d) (Fin d) ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    ‖act M v‖ ≤ ‖M‖ * ‖v‖ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]; exact ContinuousLinearMap.le_opNorm _ _

theorem norm_act_sq_le (M : Matrix (Fin d) (Fin d) ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    ‖act M v‖ ^ 2 ≤ ‖M‖ ^ 2 * ‖v‖ ^ 2 := by
  rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (norm_act_le M v) 2

theorem act_inv_act {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.det ≠ 0) (v : EuclideanSpace ℝ (Fin d)) :
    act M⁻¹ (act M v) = v := by
  rw [← act_mul, Matrix.nonsing_inv_mul _ (Ne.isUnit hM), act_one]

theorem act_act_inv {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.det ≠ 0) (v : EuclideanSpace ℝ (Fin d)) :
    act M (act M⁻¹ v) = v := by
  rw [← act_mul, Matrix.mul_nonsing_inv _ (Ne.isUnit hM), act_one]

theorem continuous_act_left (v : EuclideanSpace ℝ (Fin d)) :
    Continuous fun S : Matrix (Fin d) (Fin d) ℝ => act S v := by
  have h : (fun S : Matrix (Fin d) (Fin d) ℝ => act S v) =
      fun S => WithLp.toLp 2 (S *ᵥ WithLp.ofLp v) := by
    funext S; rfl
  rw [h]
  exact (PiLp.continuous_toLp 2 _).comp (continuous_id.matrix_mulVec continuous_const)

/-- Frobenius bound: `‖M v‖² ≤ ‖v‖² · ∑ⱼ ‖M eⱼ‖²`. -/
theorem norm_act_sq_le_sum (M : Matrix (Fin d) (Fin d) ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    ‖act M v‖ ^ 2 ≤ ‖v‖ ^ 2 * ∑ j, ‖act M (EuclideanSpace.single j 1)‖ ^ 2 := by
  have hv : v = ∑ j, v j • EuclideanSpace.single j (1 : ℝ) := by
    have := (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v
    simpa using this.symm
  have hnv : ‖v‖ ^ 2 = ∑ j, (v j) ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    simp
  have h1 : ‖act M v‖ ≤ ∑ j, |v j| * ‖act M (EuclideanSpace.single j 1)‖ := by
    have he : act M v = ∑ j, v j • act M (EuclideanSpace.single j 1) := by
      conv_lhs => rw [hv]
      simp only [act, map_sum, map_smul]
    rw [he]
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [norm_smul, Real.norm_eq_abs]
  calc ‖act M v‖ ^ 2 ≤ (∑ j, |v j| * ‖act M (EuclideanSpace.single j 1)‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ (∑ j, |v j| ^ 2) * ∑ j, ‖act M (EuclideanSpace.single j 1)‖ ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ = _ := by rw [hnv]; simp only [sq_abs]

/-! ### Weighted square sums -/

/-- `∑ₙ wₙ ‖Mₙ v‖²` in `ℝ≥0∞`. -/
def wsum (w : ℕ → ℝ) (M : ℕ → Matrix (Fin d) (Fin d) ℝ) (v : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  ∑' n, ENNReal.ofReal (w n * ‖act (M n) v‖ ^ 2)

theorem wsum_le_sum (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n) (M : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    wsum w M v ≤ ENNReal.ofReal (‖v‖ ^ 2) * ∑ j, wsum w M (EuclideanSpace.single j 1) := by
  unfold wsum
  rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable), ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun n => ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => mul_nonneg (hw n) (sq_nonneg _)),
    ← ENNReal.ofReal_mul (sq_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← Finset.mul_sum]
  calc w n * ‖act (M n) v‖ ^ 2
      ≤ w n * (‖v‖ ^ 2 * ∑ j, ‖act (M n) (EuclideanSpace.single j 1)‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (norm_act_sq_le_sum _ _) (hw n)
    _ = _ := by ring

theorem wsum_zero (w : ℕ → ℝ) (M : ℕ → Matrix (Fin d) (Fin d) ℝ) : wsum w M 0 = 0 := by
  simp [wsum]

theorem ofReal_le_wsum (w : ℕ → ℝ) (M : ℕ → Matrix (Fin d) (Fin d) ℝ) (v : EuclideanSpace ℝ (Fin d))
    (n : ℕ) : ENNReal.ofReal (w n * ‖act (M n) v‖ ^ 2) ≤ wsum w M v :=
  le_tsum (f := fun n => ENNReal.ofReal (w n * ‖act (M n) v‖ ^ 2)) n

/-- Finiteness of a weighted sum under a geometric bound on its terms. -/
theorem wsum_lt_top {w : ℕ → ℝ} {M : ℕ → Matrix (Fin d) (Fin d) ℝ} {v : EuclideanSpace ℝ (Fin d)}
    {C c : ℝ} (hC : 0 ≤ C) (hc : 0 < c) (h : ∀ n, w n * ‖act (M n) v‖ ^ 2 ≤ C * Real.exp (-(c * n))) :
    wsum w M v < ⊤ := by
  have hs : Summable fun n : ℕ => C * Real.exp (-(c * n)) := by
    have : (fun n : ℕ => C * Real.exp (-(c * n))) = fun n : ℕ => C * Real.exp (-c) ^ n := by
      funext n; rw [← Real.exp_nat_mul]; ring_nf
    rw [this]
    exact (summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (neg_lt_zero.2 hc))).mul_left C
  calc wsum w M v ≤ ∑' n : ℕ, ENNReal.ofReal (C * Real.exp (-(c * n))) :=
        tsum_le_tsum fun n => ENNReal.ofReal_le_ofReal (h n)
    _ = ENNReal.ofReal (∑' n : ℕ, C * Real.exp (-(c * n))) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg hC (Real.exp_pos _).le) hs).symm
    _ < ⊤ := ENNReal.ofReal_lt_top

/-! ### Forward and backward iterates -/

variable [MeasurableSpace X]

/-- Forward iterate `A⁽ⁿ⁾(x) : V_x → V_{Tⁿx}`. -/
def fwdIt (A : X → Matrix (Fin d) (Fin d) ℝ) (T : X ≃ᵐ X) (n : ℕ) (x : X) :
    Matrix (Fin d) (Fin d) ℝ :=
  cocycle A T n x

/-- Backward iterate `A⁽⁻ⁿ⁾(x) = (A⁽ⁿ⁾(T⁻ⁿx))⁻¹ : V_x → V_{T⁻ⁿx}`. -/
def bwdIt (A : X → Matrix (Fin d) (Fin d) ℝ) (T : X ≃ᵐ X) (n : ℕ) (x : X) :
    Matrix (Fin d) (Fin d) ℝ :=
  (cocycle A T n ((⇑T.symm)^[n] x))⁻¹

variable {A : X → Matrix (Fin d) (Fin d) ℝ} {T : X ≃ᵐ X}

@[simp] theorem fwdIt_zero (x : X) : fwdIt A T 0 x = 1 := rfl

@[simp] theorem bwdIt_zero (x : X) : bwdIt A T 0 x = 1 := by simp [bwdIt]

theorem fwdIt_succ (n : ℕ) (x : X) : fwdIt A T (n + 1) x = fwdIt A T n (T x) * A x := rfl

theorem bwdIt_succ_mul {x : X} (hA : (A x).det ≠ 0) (n : ℕ) :
    bwdIt A T (n + 1) (T x) * A x = bwdIt A T n x := by
  have h1 : (⇑T.symm)^[n + 1] (T x) = (⇑T.symm)^[n] x := by
    rw [Function.iterate_succ_apply, T.symm_apply_apply]
  have h2 : (⇑T)^[n] ((⇑T.symm)^[n] x) = x :=
    (Function.LeftInverse.iterate (f := ⇑T.symm) (g := ⇑T) T.apply_symm_apply n) x
  have h3 : cocycle A T (n + 1) ((⇑T.symm)^[n] x) = A x * cocycle A T n ((⇑T.symm)^[n] x) := by
    rw [add_comm, cocycle_add, cocycle_one, h2]
  rw [bwdIt, h1, h3, Matrix.mul_inv_rev, mul_assoc, Matrix.nonsing_inv_mul _ (Ne.isUnit hA),
    mul_one, bwdIt]

theorem measurable_fwdIt (hAm : Measurable A) (n : ℕ) : Measurable (fwdIt A T n) :=
  measurable_cocycle hAm T.measurable n

theorem measurable_bwdIt (hAm : Measurable A) (n : ℕ) : Measurable (bwdIt A T n) :=
  measurable_inv_matrix.comp ((measurable_cocycle hAm T.measurable n).comp
    (T.symm.measurable.iterate n))

/-! ### The unstable and centre-stable square norms -/

/-- `uSq a x v = ∑ₙ e^{2an} ‖A^{-n}_x v‖²` (Lyapunov square norm on `E^u`, `a = λ − ε`). -/
def uSq (A : X → Matrix (Fin d) (Fin d) ℝ) (T : X ≃ᵐ X) (a : ℝ) (x : X)
    (v : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  wsum (fun n => Real.exp (2 * a * n)) (fun n => bwdIt A T n x) v

/-- `csSq b x v = ∑ₙ e^{-2bn} ‖Aⁿ_x v‖²` (Lyapunov square norm on `E^{cs}`, `b = ε`). -/
def csSq (A : X → Matrix (Fin d) (Fin d) ℝ) (T : X ≃ᵐ X) (b : ℝ) (x : X)
    (v : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  wsum (fun n => Real.exp (-(2 * b * n))) (fun n => fwdIt A T n x) v

theorem ofReal_norm_sq_le_uSq (a : ℝ) (x : X) (v : EuclideanSpace ℝ (Fin d)) :
    ENNReal.ofReal (‖v‖ ^ 2) ≤ uSq A T a x v := by
  unfold uSq
  simpa using ofReal_le_wsum (fun n => Real.exp (2 * a * n)) (fun n => bwdIt A T n x) v 0

theorem ofReal_norm_sq_le_csSq (b : ℝ) (x : X) (v : EuclideanSpace ℝ (Fin d)) :
    ENNReal.ofReal (‖v‖ ^ 2) ≤ csSq A T b x v := by
  unfold csSq
  simpa using ofReal_le_wsum (fun n => Real.exp (-(2 * b * n))) (fun n => fwdIt A T n x) v 0

/-- **Exact recursion on `E^u`**: `‖A v‖'²_{Tx} = ‖A v‖² + e^{2a} ‖v‖'²_x`. -/
theorem uSq_apply {x : X} (hA : (A x).det ≠ 0) (a : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    uSq A T a (T x) (act (A x) v) =
      ENNReal.ofReal (‖act (A x) v‖ ^ 2) + ENNReal.ofReal (Real.exp (2 * a)) * uSq A T a x v := by
  unfold uSq wsum
  rw [tsum_eq_zero_add' CompleteLattice.summable, ← ENNReal.tsum_mul_left]
  congr 1
  · simp
  · congr 1; funext n
    dsimp only
    rw [← act_mul, bwdIt_succ_mul hA, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← mul_assoc,
      ← Real.exp_add]
    congr 3; push_cast; ring

/-- **Exact recursion on `E^{cs}`**: `‖v‖'²_x = ‖v‖² + e^{-2b} ‖A v‖'²_{Tx}`. -/
theorem csSq_eq (b : ℝ) (x : X) (v : EuclideanSpace ℝ (Fin d)) :
    csSq A T b x v =
      ENNReal.ofReal (‖v‖ ^ 2) + ENNReal.ofReal (Real.exp (-(2 * b))) * csSq A T b (T x) (act (A x) v) := by
  unfold csSq wsum
  rw [tsum_eq_zero_add' CompleteLattice.summable, ← ENNReal.tsum_mul_left]
  congr 1
  · simp
  · congr 1; funext n
    dsimp only
    rw [fwdIt_succ, act_mul, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← mul_assoc,
      ← Real.exp_add]
    congr 3; push_cast; ring

private theorem ofReal_exp_mul_ofReal_exp_neg (t : ℝ) :
    ENNReal.ofReal (Real.exp t) * ENNReal.ofReal (Real.exp (-t)) = 1 := by
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
    ENNReal.ofReal_one]

/-- Expansion on `E^u`: `e^{2a} ‖v‖'²_x ≤ ‖A v‖'²_{Tx}`. -/
theorem uSq_expand {x : X} (hA : (A x).det ≠ 0) (a : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    ENNReal.ofReal (Real.exp (2 * a)) * uSq A T a x v ≤ uSq A T a (T x) (act (A x) v) := by
  rw [uSq_apply hA]; exact le_add_self

/-- Backward contraction on `E^u`: `‖v‖'²_x ≤ e^{-2a} ‖A v‖'²_{Tx}`. -/
theorem uSq_le_of_apply {x : X} (hA : (A x).det ≠ 0) (a : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    uSq A T a x v ≤ ENNReal.ofReal (Real.exp (-(2 * a))) * uSq A T a (T x) (act (A x) v) := by
  calc uSq A T a x v
      = ENNReal.ofReal (Real.exp (-(2 * a))) * (ENNReal.ofReal (Real.exp (2 * a)) * uSq A T a x v) := by
        rw [← mul_assoc, mul_comm (ENNReal.ofReal _), ofReal_exp_mul_ofReal_exp_neg, one_mul]
    _ ≤ _ := mul_le_mul_right (uSq_expand hA a v) _

/-- Slow growth on `E^{cs}`: `‖A v‖'²_{Tx} ≤ e^{2b} ‖v‖'²_x`. -/
theorem csSq_contract (b : ℝ) (x : X) (v : EuclideanSpace ℝ (Fin d)) :
    csSq A T b (T x) (act (A x) v) ≤ ENNReal.ofReal (Real.exp (2 * b)) * csSq A T b x v := by
  calc csSq A T b (T x) (act (A x) v)
      = ENNReal.ofReal (Real.exp (2 * b)) *
          (ENNReal.ofReal (Real.exp (-(2 * b))) * csSq A T b (T x) (act (A x) v)) := by
        rw [← mul_assoc, ofReal_exp_mul_ofReal_exp_neg, one_mul]
    _ ≤ _ := by
        refine mul_le_mul_right ?_ _
        rw [csSq_eq b x v]; exact le_add_self

theorem measurable_wsum {w : ℕ → ℝ} {M : ℕ → X → Matrix (Fin d) (Fin d) ℝ}
    (hM : ∀ n, Measurable (M n)) (v : EuclideanSpace ℝ (Fin d)) :
    Measurable fun x => wsum w (fun n => M n x) v := by
  unfold wsum
  refine Measurable.tsum fun n => ?_
  refine Measurable.ennreal_ofReal ?_
  exact measurable_const.mul
    (((continuous_norm.comp (continuous_act_left v)).measurable.comp (hM n)).pow_const 2)

/-! ### The Lyapunov norm on `V` -/

/-- The Lyapunov square norm `‖v‖'²_x = ‖P v‖'^u² + ‖v − P v‖'^{cs}²`, written with matrices
(so that measurability in `x` is immediate); see `lyapSq_eq`. -/
def lyapSq (A P : X → Matrix (Fin d) (Fin d) ℝ) (T : X ≃ᵐ X) (a b : ℝ) (x : X)
    (v : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  wsum (fun n => Real.exp (2 * a * n)) (fun n => bwdIt A T n x * P x) v +
    wsum (fun n => Real.exp (-(2 * b * n))) (fun n => fwdIt A T n x * (1 - P x)) v

/-- The Lyapunov norm `‖v‖'_x` (meaningful where `lyapSq` is finite). -/
def lyapNorm (A P : X → Matrix (Fin d) (Fin d) ℝ) (T : X ≃ᵐ X) (a b : ℝ) (x : X)
    (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.sqrt (lyapSq A P T a b x v).toReal

variable {P : X → Matrix (Fin d) (Fin d) ℝ}

theorem lyapSq_eq (a b : ℝ) (x : X) (v : EuclideanSpace ℝ (Fin d)) :
    lyapSq A P T a b x v = uSq A T a x (act (P x) v) + csSq A T b x (v - act (P x) v) := by
  simp only [lyapSq, uSq, csSq, wsum, act_mul, act_sub_left, act_one]

theorem measurable_lyapSq (hAm : Measurable A) (hPm : Measurable P) (a b : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) : Measurable fun x => lyapSq A P T a b x v :=
  (measurable_wsum (fun n => (measurable_bwdIt hAm n).mul hPm) v).add
    (measurable_wsum (fun n => (measurable_fwdIt hAm n).mul (measurable_const.sub hPm)) v)

/-- On `E^u(x)` the Lyapunov norm is the unstable one. -/
theorem lyapSq_of_mem_u {a b : ℝ} {x : X} {v : EuclideanSpace ℝ (Fin d)} (hv : act (P x) v = v) :
    lyapSq A P T a b x v = uSq A T a x v := by
  rw [lyapSq_eq, hv, sub_self]; simp [csSq, wsum_zero]

/-- On `E^{cs}(x)` the Lyapunov norm is the centre-stable one. -/
theorem lyapSq_of_mem_cs {a b : ℝ} {x : X} {v : EuclideanSpace ℝ (Fin d)} (hv : act (P x) v = 0) :
    lyapSq A P T a b x v = csSq A T b x v := by
  rw [lyapSq_eq, hv, sub_zero]; simp [uSq, wsum_zero]

/-- Equivariance of the projections, at the level of vectors. -/
theorem act_P_apply {x : X} (hc : A x * P x = P (T x) * A x) (v : EuclideanSpace ℝ (Fin d)) :
    act (P (T x)) (act (A x) v) = act (A x) (act (P x) v) := by
  rw [← act_mul, ← act_mul, hc]

/-- **Expansion on `E^u`** in the Lyapunov norm: `e^{2a}‖v‖'²_x ≤ ‖A v‖'²_{Tx}` for `v ∈ E^u(x)`. -/
theorem lyapSq_expand {a b : ℝ} {x : X} (hA : (A x).det ≠ 0) (hc : A x * P x = P (T x) * A x)
    {v : EuclideanSpace ℝ (Fin d)} (hv : act (P x) v = v) :
    ENNReal.ofReal (Real.exp (2 * a)) * lyapSq A P T a b x v ≤
      lyapSq A P T a b (T x) (act (A x) v) := by
  have hv' : act (P (T x)) (act (A x) v) = act (A x) v := by rw [act_P_apply hc, hv]
  rw [lyapSq_of_mem_u hv, lyapSq_of_mem_u hv']
  exact uSq_expand hA a v

/-- **Slow growth on `E^{cs}`** in the Lyapunov norm: `‖A v‖'²_{Tx} ≤ e^{2b}‖v‖'²_x`
for `v ∈ E^{cs}(x)`. -/
theorem lyapSq_contract {a b : ℝ} {x : X} (hc : A x * P x = P (T x) * A x)
    {v : EuclideanSpace ℝ (Fin d)} (hv : act (P x) v = 0) :
    lyapSq A P T a b (T x) (act (A x) v) ≤
      ENNReal.ofReal (Real.exp (2 * b)) * lyapSq A P T a b x v := by
  have hv' : act (P (T x)) (act (A x) v) = 0 := by rw [act_P_apply hc, hv, act_zero]
  rw [lyapSq_of_mem_cs hv, lyapSq_of_mem_cs hv']
  exact csSq_contract b x v

/-- **Lower comparison** `‖v‖² ≤ 2 ‖v‖'²_x` (everywhere). -/
theorem ofReal_norm_sq_le_two_mul_lyapSq (a b : ℝ) (x : X) (v : EuclideanSpace ℝ (Fin d)) :
    ENNReal.ofReal (‖v‖ ^ 2) ≤ 2 * lyapSq A P T a b x v := by
  rw [lyapSq_eq]
  set u := act (P x) v
  have h1 := ofReal_norm_sq_le_uSq (A := A) (T := T) a x u
  have h2 := ofReal_norm_sq_le_csSq (A := A) (T := T) b x (v - u)
  have hr : ‖v‖ ^ 2 ≤ 2 * (‖u‖ ^ 2 + ‖v - u‖ ^ 2) := by
    have := norm_add_le u (v - u)
    rw [add_sub_cancel] at this
    have h2 := pow_le_pow_left₀ (norm_nonneg _) this 2
    nlinarith [sq_nonneg (‖u‖ - ‖v - u‖)]
  calc ENNReal.ofReal (‖v‖ ^ 2) ≤ ENNReal.ofReal (2 * (‖u‖ ^ 2 + ‖v - u‖ ^ 2)) :=
        ENNReal.ofReal_le_ofReal hr
    _ = 2 * (ENNReal.ofReal (‖u‖ ^ 2) + ENNReal.ofReal (‖v - u‖ ^ 2)) := by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
        simp
    _ ≤ _ := by gcongr

/-- The (squared) comparison function `kSq x = ∑ⱼ ‖eⱼ‖'²_x`. -/
def kSq (A P : X → Matrix (Fin d) (Fin d) ℝ) (T : X ≃ᵐ X) (a b : ℝ) (x : X) : ℝ≥0∞ :=
  ∑ j, lyapSq A P T a b x (EuclideanSpace.single j 1)

theorem measurable_kSq (hAm : Measurable A) (hPm : Measurable P) (a b : ℝ) :
    Measurable (kSq A P T a b) :=
  Finset.measurable_sum _ fun _ _ => measurable_lyapSq hAm hPm a b _

/-- **Upper comparison** `‖v‖'²_x ≤ ‖v‖² · kSq x` (everywhere). -/
theorem lyapSq_le_kSq (a b : ℝ) (x : X) (v : EuclideanSpace ℝ (Fin d)) :
    lyapSq A P T a b x v ≤ ENNReal.ofReal (‖v‖ ^ 2) * kSq A P T a b x := by
  unfold kSq lyapSq
  rw [Finset.sum_add_distrib, mul_add]
  exact add_le_add (wsum_le_sum _ (fun n => (Real.exp_pos _).le) _ v)
    (wsum_le_sum _ (fun n => (Real.exp_pos _).le) _ v)

/-! ### One-step distortion -/

/-- `‖A v‖'²_{Tx} ≤ (‖A‖² + e^{2a} + e^{2b}) ‖v‖'²_x`. -/
theorem lyapSq_apply_le {a b : ℝ} {x : X} (hA : (A x).det ≠ 0) (hc : A x * P x = P (T x) * A x)
    (v : EuclideanSpace ℝ (Fin d)) :
    lyapSq A P T a b (T x) (act (A x) v) ≤
      ENNReal.ofReal (‖A x‖ ^ 2 + Real.exp (2 * a) + Real.exp (2 * b)) * lyapSq A P T a b x v := by
  rw [lyapSq_eq, lyapSq_eq, act_P_apply hc, ← act_sub]
  set u := act (P x) v
  set s := v - u
  rw [uSq_apply hA]
  have h1 : ENNReal.ofReal (‖act (A x) u‖ ^ 2) ≤ ENNReal.ofReal (‖A x‖ ^ 2) * uSq A T a x u := by
    calc ENNReal.ofReal (‖act (A x) u‖ ^ 2) ≤ ENNReal.ofReal (‖A x‖ ^ 2 * ‖u‖ ^ 2) :=
          ENNReal.ofReal_le_ofReal (norm_act_sq_le _ _)
      _ = ENNReal.ofReal (‖u‖ ^ 2) * ENNReal.ofReal (‖A x‖ ^ 2) := by
          rw [ENNReal.ofReal_mul (sq_nonneg _), mul_comm]
      _ ≤ uSq A T a x u * ENNReal.ofReal (‖A x‖ ^ 2) :=
          mul_le_mul_left (ofReal_norm_sq_le_uSq a x u) _
      _ = _ := mul_comm _ _
  have h2 := csSq_contract (A := A) (T := T) b x s
  have e1 : 0 ≤ ‖A x‖ ^ 2 := sq_nonneg _
  have e2 : 0 ≤ Real.exp (2 * a) := (Real.exp_pos _).le
  have e3 : 0 ≤ Real.exp (2 * b) := (Real.exp_pos _).le
  calc ENNReal.ofReal (‖act (A x) u‖ ^ 2) + ENNReal.ofReal (Real.exp (2 * a)) * uSq A T a x u +
        csSq A T b (T x) (act (A x) s)
      ≤ ENNReal.ofReal (‖A x‖ ^ 2) * uSq A T a x u +
          ENNReal.ofReal (Real.exp (2 * a)) * uSq A T a x u +
          ENNReal.ofReal (Real.exp (2 * b)) * csSq A T b x s := by gcongr
    _ ≤ ENNReal.ofReal (‖A x‖ ^ 2 + Real.exp (2 * a) + Real.exp (2 * b)) * uSq A T a x u +
          ENNReal.ofReal (‖A x‖ ^ 2 + Real.exp (2 * a) + Real.exp (2 * b)) * csSq A T b x s := by
        rw [← add_mul, ← ENNReal.ofReal_add e1 e2]
        exact add_le_add (mul_le_mul_left (ENNReal.ofReal_le_ofReal (by linarith)) _)
          (mul_le_mul_left (ENNReal.ofReal_le_ofReal (by linarith)) _)
    _ = _ := by rw [mul_add]

/-- `‖v‖'²_x ≤ (e^{-2a} + ‖A⁻¹‖² + e^{-2b}) ‖A v‖'²_{Tx}`. -/
theorem lyapSq_le_apply {a b : ℝ} {x : X} (hA : (A x).det ≠ 0) (hc : A x * P x = P (T x) * A x)
    (v : EuclideanSpace ℝ (Fin d)) :
    lyapSq A P T a b x v ≤
      ENNReal.ofReal (Real.exp (-(2 * a)) + ‖(A x)⁻¹‖ ^ 2 + Real.exp (-(2 * b))) *
        lyapSq A P T a b (T x) (act (A x) v) := by
  rw [lyapSq_eq, lyapSq_eq, act_P_apply hc, ← act_sub]
  set u := act (P x) v
  set s := v - u
  have h1 := uSq_le_of_apply (T := T) hA a u
  have h2 : ENNReal.ofReal (‖s‖ ^ 2) ≤
      ENNReal.ofReal (‖(A x)⁻¹‖ ^ 2) * csSq A T b (T x) (act (A x) s) := by
    calc ENNReal.ofReal (‖s‖ ^ 2) ≤ ENNReal.ofReal (‖(A x)⁻¹‖ ^ 2 * ‖act (A x) s‖ ^ 2) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have := norm_act_sq_le (A x)⁻¹ (act (A x) s)
          rwa [act_inv_act hA] at this
      _ = ENNReal.ofReal (‖(A x)⁻¹‖ ^ 2) * ENNReal.ofReal (‖act (A x) s‖ ^ 2) :=
          ENNReal.ofReal_mul (sq_nonneg _)
      _ ≤ _ := mul_le_mul_right (ofReal_norm_sq_le_csSq b (T x) _) _
  have e1 : 0 ≤ Real.exp (-(2 * a)) := (Real.exp_pos _).le
  have e2 : 0 ≤ ‖(A x)⁻¹‖ ^ 2 := sq_nonneg _
  have e3 : 0 ≤ Real.exp (-(2 * b)) := (Real.exp_pos _).le
  rw [csSq_eq b x s, mul_add]
  calc uSq A T a x u + (ENNReal.ofReal (‖s‖ ^ 2) +
        ENNReal.ofReal (Real.exp (-(2 * b))) * csSq A T b (T x) (act (A x) s))
      ≤ ENNReal.ofReal (Real.exp (-(2 * a))) * uSq A T a (T x) (act (A x) u) +
          (ENNReal.ofReal (‖(A x)⁻¹‖ ^ 2) * csSq A T b (T x) (act (A x) s) +
            ENNReal.ofReal (Real.exp (-(2 * b))) * csSq A T b (T x) (act (A x) s)) := by
        gcongr
    _ ≤ _ := by
        rw [← add_mul, ← ENNReal.ofReal_add e2 e3]
        exact add_le_add (mul_le_mul_left (ENNReal.ofReal_le_ofReal (by linarith)) _)
          (mul_le_mul_left (ENNReal.ofReal_le_ofReal (by linarith)) _)

end RenormalisationCLT.PesinCharts
