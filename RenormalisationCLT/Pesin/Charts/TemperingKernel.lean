import ErgodicTheory.TwoSided.SplittingAngle

/-!
# The tempering kernel lemma

Let `T : X ≃ᵐ X` be invertible and `f : X → ℝ` measurable.  If `f` grows at most
subexponentially along both the forward and the backward orbit of `x`
(`SubexpAlong T f x ∧ SubexpAlong T.symm f x`), then

  `K(x) = sup_{n ∈ ℤ} f(Tⁿx) e^{-ε|n|}`

is finite, `f x ≤ K x`, and `K (T^{±1} x) ≤ e^{ε} K x`.  We realise `K` as an
`ℝ≥0∞`-valued supremum (`kernelENN`, measurable for free, and satisfying the one-step bounds
*everywhere*), and then as a real function `temperedKernel ≥ 1` (equal to `1` on the
`T`-invariant set where `kernelENN = ∞`).

* `kernelENN_apply_le`, `kernelENN_symm_apply_le` : `K(T^{±1}x) ≤ e^ε K(x)` (everywhere).
* `kernelENN_lt_top` : finiteness under two-sided subexponential growth.
* `temperedKernel` and its properties (`measurable_temperedKernel`, `one_le_temperedKernel`,
  `temperedKernel_apply_le`, `temperedKernel_symm_apply_le`, `le_temperedKernel`).
* `ae_subexpAlong_of_abs_log_sub_le` : for ergodic `T`, a log-coboundary bound
  `|log f(Tx) − log f(x)| ≤ g ∈ L¹` gives two-sided subexponential growth a.e. (Birkhoff, via
  `ErgodicTheory.tendsto_inv_mul_comp_iterate_of_abs_sub_le`).
* `exists_tempered_kernel`, `exists_tempered_kernel_of_abs_log_sub_le` : packaged statements.

Reference: Barreira–Pesin, *Nonuniform hyperbolicity*, Lemma 3.5.7; Katok–Hasselblatt S.2.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

noncomputable section

set_option linter.unusedSectionVars false

namespace RenormalisationCLT.PesinCharts

variable {X : Type*} [MeasurableSpace X]

/-- `f` grows at most subexponentially along the `T`-orbit of `x`:
for every `δ > 0`, eventually `f (Tⁿ x) ≤ e^{δ n}`. -/
def SubexpAlong (T : X → X) (f : X → ℝ) (x : X) : Prop :=
  ∀ δ > 0, ∀ᶠ n : ℕ in atTop, f (T^[n] x) ≤ Real.exp (δ * n)

theorem le_exp_log (y : ℝ) : y ≤ Real.exp (Real.log y) := by
  rcases lt_trichotomy y 0 with h | h | h
  · exact h.le.trans (Real.exp_pos _).le
  · rw [h]; exact (Real.exp_pos _).le
  · rw [Real.exp_log h]

/-- `(1/n) log f(Tⁿx) → 0` implies subexponential growth. -/
theorem subexpAlong_of_tendsto {T : X → X} {f : X → ℝ} {x : X}
    (h : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * Real.log (f (T^[n] x))) atTop (𝓝 0)) :
    SubexpAlong T f x := by
  intro δ hδ
  filter_upwards [(tendsto_order.1 h).2 δ hδ, eventually_ge_atTop 1] with n hn hn1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  refine (le_exp_log _).trans (Real.exp_le_exp.2 ?_)
  rw [inv_mul_lt_iff₀ hn0] at hn
  linarith

/-- One-sided part of the kernel: `sup_n f(Tⁿx) e^{-εn}` (with `f` truncated at `0`). -/
def fwdKernel (T : X → X) (ε : ℝ) (f : X → ℝ) (x : X) : ℝ≥0∞ :=
  ⨆ n : ℕ, ENNReal.ofReal (f (T^[n] x)) * ENNReal.ofReal (Real.exp (-(ε * n)))

/-- The (extended-real) tempering kernel `sup_{n ∈ ℤ} f(Tⁿx) e^{-ε|n|}`. -/
def kernelENN (T : X ≃ᵐ X) (ε : ℝ) (f : X → ℝ) (x : X) : ℝ≥0∞ :=
  fwdKernel T ε f x ⊔ fwdKernel T.symm ε f x

theorem kernelENN_symm (T : X ≃ᵐ X) (ε : ℝ) (f : X → ℝ) :
    kernelENN T.symm ε f = kernelENN T ε f := by
  funext x; simp [kernelENN, sup_comm]

theorem measurable_fwdKernel {T : X → X} (hT : Measurable T) (ε : ℝ) {f : X → ℝ}
    (hf : Measurable f) : Measurable (fwdKernel T ε f) :=
  Measurable.iSup fun n => (hf.comp (hT.iterate n)).ennreal_ofReal.mul_const _

theorem measurable_kernelENN (T : X ≃ᵐ X) (ε : ℝ) {f : X → ℝ} (hf : Measurable f) :
    Measurable (kernelENN T ε f) :=
  (measurable_fwdKernel T.measurable ε hf).sup (measurable_fwdKernel T.symm.measurable ε hf)

theorem term_le_fwdKernel (T : X → X) (ε : ℝ) (f : X → ℝ) (x : X) (n : ℕ) :
    ENNReal.ofReal (f (T^[n] x)) * ENNReal.ofReal (Real.exp (-(ε * n))) ≤ fwdKernel T ε f x :=
  le_iSup (fun n : ℕ => ENNReal.ofReal (f (T^[n] x)) * ENNReal.ofReal (Real.exp (-(ε * n)))) n

theorem ofReal_le_fwdKernel (T : X → X) (ε : ℝ) (f : X → ℝ) (x : X) :
    ENNReal.ofReal (f x) ≤ fwdKernel T ε f x := by
  simpa using term_le_fwdKernel T ε f x 0

private theorem ofReal_exp_shift (ε : ℝ) (n : ℕ) :
    ENNReal.ofReal (Real.exp (-(ε * n))) =
      ENNReal.ofReal (Real.exp ε) * ENNReal.ofReal (Real.exp (-(ε * (n + 1 : ℕ)))) := by
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 2; push_cast; ring

private theorem ofReal_exp_succ_le {ε : ℝ} (hε : 0 ≤ ε) (n : ℕ) :
    ENNReal.ofReal (Real.exp (-(ε * (n + 1 : ℕ)))) ≤ ENNReal.ofReal (Real.exp (-(ε * n))) := by
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  push_cast; nlinarith

private theorem one_le_ofReal_exp {ε : ℝ} (hε : 0 ≤ ε) : 1 ≤ ENNReal.ofReal (Real.exp ε) := by
  rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (Real.one_le_exp hε)

/-- The forward half of the kernel at `T x` is at most `e^ε` times the forward half at `x`. -/
theorem fwdKernel_apply_le (T : X → X) (ε : ℝ) (f : X → ℝ) (x : X) :
    fwdKernel T ε f (T x) ≤ ENNReal.ofReal (Real.exp ε) * fwdKernel T ε f x := by
  refine iSup_le fun n => ?_
  rw [← Function.iterate_succ_apply, ofReal_exp_shift ε n, mul_left_comm]
  exact mul_le_mul_right (term_le_fwdKernel T ε f x (n + 1)) _

/-- **One-step tempering of the kernel**: `K(Tx) ≤ e^ε K(x)`, everywhere. -/
theorem kernelENN_apply_le (T : X ≃ᵐ X) {ε : ℝ} (hε : 0 ≤ ε) (f : X → ℝ) (x : X) :
    kernelENN T ε f (T x) ≤ ENNReal.ofReal (Real.exp ε) * kernelENN T ε f x := by
  refine sup_le ((fwdKernel_apply_le T ε f x).trans
    (mul_le_mul_right le_sup_left _)) ?_
  refine iSup_le fun n => ?_
  cases n with
  | zero =>
    have h := term_le_fwdKernel T ε f x 1
    rw [Function.iterate_one] at h
    simp only [Function.iterate_zero, id_eq, Nat.cast_zero, mul_zero, neg_zero,
      Real.exp_zero, ENNReal.ofReal_one, mul_one]
    calc ENNReal.ofReal (f (T x))
        = ENNReal.ofReal (Real.exp ε) *
            (ENNReal.ofReal (f (T x)) * ENNReal.ofReal (Real.exp (-(ε * (1 : ℕ))))) := by
          rw [mul_left_comm, ← ofReal_exp_shift ε 0]; simp
      _ ≤ ENNReal.ofReal (Real.exp ε) * kernelENN T ε f x :=
          mul_le_mul_right (h.trans le_sup_left) _
  | succ n =>
    rw [Function.iterate_succ_apply, MeasurableEquiv.symm_apply_apply]
    calc ENNReal.ofReal (f ((⇑T.symm)^[n] x)) * ENNReal.ofReal (Real.exp (-(ε * (n + 1 : ℕ))))
        ≤ ENNReal.ofReal (f ((⇑T.symm)^[n] x)) * ENNReal.ofReal (Real.exp (-(ε * n))) :=
          mul_le_mul_right (ofReal_exp_succ_le hε n) _
      _ ≤ kernelENN T ε f x := (term_le_fwdKernel _ ε f x n).trans le_sup_right
      _ ≤ _ := le_mul_of_one_le_left bot_le (one_le_ofReal_exp hε)

/-- **One-step tempering of the kernel**: `K(T⁻¹x) ≤ e^ε K(x)`, everywhere. -/
theorem kernelENN_symm_apply_le (T : X ≃ᵐ X) {ε : ℝ} (hε : 0 ≤ ε) (f : X → ℝ) (x : X) :
    kernelENN T ε f (T.symm x) ≤ ENNReal.ofReal (Real.exp ε) * kernelENN T ε f x := by
  have := kernelENN_apply_le T.symm hε f x
  rwa [kernelENN_symm] at this

theorem le_kernelENN (T : X ≃ᵐ X) (ε : ℝ) (f : X → ℝ) (x : X) :
    ENNReal.ofReal (f x) ≤ kernelENN T ε f x :=
  (ofReal_le_fwdKernel _ ε f x).trans le_sup_left

/-- Finiteness of the forward half under subexponential growth. -/
theorem fwdKernel_lt_top {T : X → X} {ε : ℝ} (hε : 0 < ε) {f : X → ℝ} {x : X}
    (h : SubexpAlong T f x) : fwdKernel T ε f x < ⊤ := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h ε hε)
  set a : ℕ → ℝ≥0∞ := fun n =>
    ENNReal.ofReal (f (T^[n] x)) * ENNReal.ofReal (Real.exp (-(ε * n)))
  have hbound : ∀ n, a n ≤ (∑ i ∈ Finset.range N, a i) + 1 := by
    intro n
    by_cases hn : n < N
    · exact (Finset.single_le_sum (f := a) (fun _ _ => bot_le)
        (Finset.mem_range.2 hn)).trans le_self_add
    · refine le_add_left ?_
      have h1 : ENNReal.ofReal (f (T^[n] x)) ≤ ENNReal.ofReal (Real.exp (ε * n)) :=
        ENNReal.ofReal_le_ofReal (hN n (not_lt.1 hn))
      calc a n ≤ ENNReal.ofReal (Real.exp (ε * n)) * ENNReal.ofReal (Real.exp (-(ε * n))) :=
            mul_le_mul_left h1 _
        _ = 1 := by
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, add_neg_cancel,
            Real.exp_zero, ENNReal.ofReal_one]
  refine lt_of_le_of_lt (iSup_le hbound) ?_
  refine ENNReal.add_lt_top.2 ⟨ENNReal.sum_lt_top.2 fun i _ => ?_, ENNReal.one_lt_top⟩
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

theorem kernelENN_lt_top (T : X ≃ᵐ X) {ε : ℝ} (hε : 0 < ε) {f : X → ℝ} {x : X}
    (h : SubexpAlong T f x) (h' : SubexpAlong T.symm f x) : kernelENN T ε f x < ⊤ :=
  max_lt (fwdKernel_lt_top hε h) (fwdKernel_lt_top hε h')

theorem kernelENN_apply_eq_top_iff (T : X ≃ᵐ X) {ε : ℝ} (hε : 0 ≤ ε) (f : X → ℝ) (x : X) :
    kernelENN T ε f (T x) = ⊤ ↔ kernelENN T ε f x = ⊤ := by
  have hc : ENNReal.ofReal (Real.exp ε) ≠ ⊤ := ENNReal.ofReal_ne_top
  constructor
  · intro h
    by_contra hx
    have := kernelENN_apply_le T hε f x
    rw [h, top_le_iff] at this
    exact ENNReal.mul_ne_top hc hx this
  · intro h
    by_contra hx
    have := kernelENN_symm_apply_le T hε f (T x)
    rw [MeasurableEquiv.symm_apply_apply, h, top_le_iff] at this
    exact ENNReal.mul_ne_top hc hx this

/-- The real tempering kernel: `max 1 K(x)` where `K = kernelENN T ε f` is finite, and `1` on the
(`T`-invariant) set where it is infinite. -/
def temperedKernel (T : X ≃ᵐ X) (ε : ℝ) (f : X → ℝ) (x : X) : ℝ :=
  if kernelENN T ε f x = ⊤ then 1 else max 1 (kernelENN T ε f x).toReal

theorem measurable_temperedKernel (T : X ≃ᵐ X) (ε : ℝ) {f : X → ℝ} (hf : Measurable f) :
    Measurable (temperedKernel T ε f) := by
  have hk := measurable_kernelENN T ε hf
  exact Measurable.ite (hk (measurableSet_singleton ⊤)) measurable_const
    (measurable_const.max hk.ennreal_toReal)

theorem one_le_temperedKernel (T : X ≃ᵐ X) (ε : ℝ) (f : X → ℝ) (x : X) :
    1 ≤ temperedKernel T ε f x := by
  unfold temperedKernel; split_ifs
  · exact le_rfl
  · exact le_max_left _ _

theorem temperedKernel_pos (T : X ≃ᵐ X) (ε : ℝ) (f : X → ℝ) (x : X) :
    0 < temperedKernel T ε f x :=
  one_pos.trans_le (one_le_temperedKernel T ε f x)

/-- Generic transfer of a one-step bound from the `ℝ≥0∞` kernel to the real kernel. -/
private theorem temperedKernel_le_of {T : X ≃ᵐ X} {ε : ℝ} (hε : 0 ≤ ε) {f : X → ℝ} {x y : X}
    (hle : kernelENN T ε f y ≤ ENNReal.ofReal (Real.exp ε) * kernelENN T ε f x)
    (htop : kernelENN T ε f y = ⊤ ↔ kernelENN T ε f x = ⊤) :
    temperedKernel T ε f y ≤ Real.exp ε * temperedKernel T ε f x := by
  have he : 1 ≤ Real.exp ε := Real.one_le_exp hε
  unfold temperedKernel
  by_cases hx : kernelENN T ε f x = ⊤
  · rw [ite_eq_left (htop.2 hx), ite_eq_left hx, mul_one]; exact he
  · rw [ite_eq_right (fun h => hx (htop.1 h)), ite_eq_right hx]
    have h1 : (kernelENN T ε f y).toReal ≤ Real.exp ε * (kernelENN T ε f x).toReal := by
      have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hx) hle
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at this
    refine max_le (he.trans (le_mul_of_one_le_right (by positivity) (le_max_left _ _))) ?_
    exact h1.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))

/-- **Tempering**: `K(Tx) ≤ e^ε K(x)` for every `x`. -/
theorem temperedKernel_apply_le (T : X ≃ᵐ X) {ε : ℝ} (hε : 0 ≤ ε) (f : X → ℝ) (x : X) :
    temperedKernel T ε f (T x) ≤ Real.exp ε * temperedKernel T ε f x :=
  temperedKernel_le_of hε (kernelENN_apply_le T hε f x) (kernelENN_apply_eq_top_iff T hε f x)

/-- **Tempering**: `K(T⁻¹x) ≤ e^ε K(x)` for every `x`. -/
theorem temperedKernel_symm_apply_le (T : X ≃ᵐ X) {ε : ℝ} (hε : 0 ≤ ε) (f : X → ℝ) (x : X) :
    temperedKernel T ε f (T.symm x) ≤ Real.exp ε * temperedKernel T ε f x := by
  refine temperedKernel_le_of hε (kernelENN_symm_apply_le T hε f x) ?_
  have := kernelENN_apply_eq_top_iff T hε f (T.symm x)
  rw [MeasurableEquiv.apply_symm_apply] at this
  exact this.symm

/-- Lower tempering bound `e^{-ε} K(x) ≤ K(Tx)`. -/
theorem temperedKernel_le_apply (T : X ≃ᵐ X) {ε : ℝ} (hε : 0 ≤ ε) (f : X → ℝ) (x : X) :
    Real.exp (-ε) * temperedKernel T ε f x ≤ temperedKernel T ε f (T x) := by
  have h := temperedKernel_symm_apply_le T hε f (T x)
  rw [MeasurableEquiv.symm_apply_apply] at h
  rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]; exact h

/-- Iterated tempering: `K(Tⁿx) ≤ e^{εn} K(x)`. -/
theorem temperedKernel_iterate_le (T : X ≃ᵐ X) {ε : ℝ} (hε : 0 ≤ ε) (f : X → ℝ) (x : X)
    (n : ℕ) : temperedKernel T ε f ((⇑T)^[n] x) ≤ Real.exp (ε * n) * temperedKernel T ε f x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    refine (temperedKernel_apply_le T hε f _).trans ?_
    calc Real.exp ε * temperedKernel T ε f ((⇑T)^[n] x)
        ≤ Real.exp ε * (Real.exp (ε * n) * temperedKernel T ε f x) :=
          mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le
      _ = _ := by rw [← mul_assoc, ← Real.exp_add]; push_cast; ring_nf

/-- Iterated tempering backwards: `K(T⁻ⁿx) ≤ e^{εn} K(x)`. -/
theorem temperedKernel_symm_iterate_le (T : X ≃ᵐ X) {ε : ℝ} (hε : 0 ≤ ε) (f : X → ℝ) (x : X)
    (n : ℕ) :
    temperedKernel T ε f ((⇑T.symm)^[n] x) ≤ Real.exp (ε * n) * temperedKernel T ε f x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    refine (temperedKernel_symm_apply_le T hε f _).trans ?_
    calc Real.exp ε * temperedKernel T ε f ((⇑T.symm)^[n] x)
        ≤ Real.exp ε * (Real.exp (ε * n) * temperedKernel T ε f x) :=
          mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le
      _ = _ := by rw [← mul_assoc, ← Real.exp_add]; push_cast; ring_nf

/-- The kernel dominates `f` wherever `f` is two-sided subexponential. -/
theorem le_temperedKernel (T : X ≃ᵐ X) {ε : ℝ} (hε : 0 < ε) {f : X → ℝ} {x : X}
    (h : SubexpAlong T f x) (h' : SubexpAlong T.symm f x) : f x ≤ temperedKernel T ε f x := by
  have hfin := (kernelENN_lt_top T hε h h').ne
  unfold temperedKernel
  rw [ite_eq_right hfin]
  refine le_trans ?_ (le_max_right _ _)
  rcases le_or_gt (f x) 0 with hf | hf
  · exact hf.trans ENNReal.toReal_nonneg
  · have := ENNReal.toReal_mono hfin (le_kernelENN T ε f x)
    rwa [ENNReal.toReal_ofReal hf.le] at this

/-- **The tempering kernel lemma.**  If `f` is measurable and, for a.e. `x`, grows at most
subexponentially along the forward and the backward orbit, then for every `ε > 0` there is a
measurable `K ≥ 1` with `f ≤ K` a.e. and `e^{-ε} K ≤ K ∘ T^{±1} ≤ e^{ε} K` everywhere. -/
theorem exists_tempered_kernel {μ : Measure X} (T : X ≃ᵐ X) {f : X → ℝ} (hf : Measurable f)
    (hsub : ∀ᵐ x ∂μ, SubexpAlong T f x ∧ SubexpAlong T.symm f x) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : X → ℝ, Measurable K ∧ (∀ x, 1 ≤ K x) ∧
      (∀ x, K (T x) ≤ Real.exp ε * K x) ∧ (∀ x, K (T.symm x) ≤ Real.exp ε * K x) ∧
      (∀ x, Real.exp (-ε) * K x ≤ K (T x)) ∧ ∀ᵐ x ∂μ, f x ≤ K x :=
  ⟨temperedKernel T ε f, measurable_temperedKernel T ε hf, one_le_temperedKernel T ε f,
    temperedKernel_apply_le T hε.le f, temperedKernel_symm_apply_le T hε.le f,
    temperedKernel_le_apply T hε.le f,
    hsub.mono fun _ hx => le_temperedKernel T hε hx.1 hx.2⟩

/-- **Log-coboundary criterion.**  For ergodic `T`, if `log f` is measurable and
`|log f(Tx) − log f(x)| ≤ g(x)` a.e. with `g ∈ L¹`, then a.e. `f` grows subexponentially along
both the forward and the backward orbit. -/
theorem ae_subexpAlong_of_abs_log_sub_le {μ : Measure X} [IsProbabilityMeasure μ]
    {T : X ≃ᵐ X} (hT : Ergodic T μ) {f g : X → ℝ} (hf : Measurable fun x => Real.log (f x))
    (hg : Integrable g μ) (hb : ∀ᵐ x ∂μ, |Real.log (f (T x)) - Real.log (f x)| ≤ g x) :
    ∀ᵐ x ∂μ, SubexpAlong T f x ∧ SubexpAlong T.symm f x := by
  have hmp : MeasurePreserving T μ μ := hT.toMeasurePreserving
  have hS : MeasurePreserving T.symm μ μ := hmp.symm T
  have h1 := ErgodicTheory.tendsto_inv_mul_comp_iterate_of_abs_sub_le hT hf hg hb
  have hg' : Integrable (g ∘ T.symm) μ := (hS.integrable_comp hg.aestronglyMeasurable).2 hg
  have hb' : ∀ᵐ x ∂μ, |Real.log (f (T.symm x)) - Real.log (f x)| ≤ (g ∘ T.symm) x := by
    filter_upwards [hS.quasiMeasurePreserving.ae hb] with x hx
    rw [MeasurableEquiv.apply_symm_apply] at hx
    rw [abs_sub_comm]; exact hx
  have h2 := ErgodicTheory.tendsto_inv_mul_comp_iterate_of_abs_sub_le hT.symm hf hg' hb'
  filter_upwards [h1, h2] with x hx hx'
  exact ⟨subexpAlong_of_tendsto hx, subexpAlong_of_tendsto hx'⟩

/-- **Tempering kernel lemma, ergodic log-coboundary form.** -/
theorem exists_tempered_kernel_of_abs_log_sub_le {μ : Measure X} [IsProbabilityMeasure μ]
    {T : X ≃ᵐ X} (hT : Ergodic T μ) {f g : X → ℝ} (hf : Measurable f)
    (hg : Integrable g μ) (hb : ∀ᵐ x ∂μ, |Real.log (f (T x)) - Real.log (f x)| ≤ g x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K : X → ℝ, Measurable K ∧ (∀ x, 1 ≤ K x) ∧
      (∀ x, K (T x) ≤ Real.exp ε * K x) ∧ (∀ x, K (T.symm x) ≤ Real.exp ε * K x) ∧
      (∀ x, Real.exp (-ε) * K x ≤ K (T x)) ∧ ∀ᵐ x ∂μ, f x ≤ K x :=
  exists_tempered_kernel T hf
    (ae_subexpAlong_of_abs_log_sub_le hT (Real.measurable_log.comp hf) hg hb) hε

end RenormalisationCLT.PesinCharts
