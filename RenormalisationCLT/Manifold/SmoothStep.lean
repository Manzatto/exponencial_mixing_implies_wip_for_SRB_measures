import Mathlib

/-!
# Smooth steps with an almost optimal slope

For `a < b` we build a `C^∞` function `k : ℝ → ℝ` with `k = 1` on `(-∞, a]`, `k = 0` on
`[b, ∞)`, `0 ≤ k ≤ 1`, which is `(10/9) / (b - a)`-Lipschitz.  It is the normalised primitive of
a smooth plateau function.  Composing with the norm of an inner product space gives smooth radial
bumps with the same Lipschitz constant.
-/

open Set Metric Real
open scoped ContDiff Topology

noncomputable section

namespace RenormalisationCLT.Manifold

/-- The plateau `β(s) = smoothTransition((s-a)/η) * smoothTransition((b-s)/η)`. -/
def plateau (a b η : ℝ) (s : ℝ) : ℝ :=
  smoothTransition ((s - a) / η) * smoothTransition ((b - s) / η)

lemma plateau_contDiff (a b η : ℝ) : ContDiff ℝ ∞ (plateau a b η) := by
  unfold plateau
  have h := (Real.smoothTransition.contDiff (n := ⊤))
  exact (h.comp (by fun_prop)).mul (h.comp (by fun_prop))

lemma plateau_continuous (a b η : ℝ) : Continuous (plateau a b η) :=
  (plateau_contDiff a b η).continuous

lemma plateau_nonneg (a b η s : ℝ) : 0 ≤ plateau a b η s :=
  mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _)

lemma plateau_le_one (a b η s : ℝ) : plateau a b η s ≤ 1 :=
  by
    unfold plateau
    have h1 := smoothTransition.le_one ((s - a) / η)
    have h2 := smoothTransition.le_one ((b - s) / η)
    have h3 := smoothTransition.nonneg ((s - a) / η)
    have h4 := smoothTransition.nonneg ((b - s) / η)
    nlinarith

lemma plateau_eq_zero_of_le {a b η s : ℝ} (hη : 0 < η) (hs : s ≤ a) : plateau a b η s = 0 := by
  unfold plateau
  rw [smoothTransition.zero_of_nonpos (x := (s - a) / η)
    (div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le), zero_mul]

lemma plateau_eq_zero_of_ge {a b η s : ℝ} (hη : 0 < η) (hs : b ≤ s) : plateau a b η s = 0 := by
  unfold plateau
  rw [smoothTransition.zero_of_nonpos (x := (b - s) / η)
    (div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le), mul_zero]

lemma plateau_eq_one {a b η s : ℝ} (hη : 0 < η) (h1 : a + η ≤ s) (h2 : s ≤ b - η) :
    plateau a b η s = 1 := by
  unfold plateau
  rw [smoothTransition.one_of_one_le, smoothTransition.one_of_one_le, mul_one]
  · rw [le_div_iff₀ hη]; linarith
  · rw [le_div_iff₀ hη]; linarith

/-- The primitive `P(t) = ∫_a^t β`. -/
def plateauPrim (a b η : ℝ) (t : ℝ) : ℝ := ∫ s in a..t, plateau a b η s

lemma plateauPrim_hasDerivAt (a b η t : ℝ) :
    HasDerivAt (plateauPrim a b η) (plateau a b η t) t :=
  intervalIntegral.integral_hasDerivAt_right
    ((plateau_continuous a b η).intervalIntegrable _ _)
    ((plateau_continuous a b η).stronglyMeasurableAtFilter _ _)
    (plateau_continuous a b η).continuousAt

lemma plateauPrim_contDiff (a b η : ℝ) : ContDiff ℝ ∞ (plateauPrim a b η) := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun t => (plateauPrim_hasDerivAt a b η t).differentiableAt, ?_⟩
  have : deriv (plateauPrim a b η) = plateau a b η :=
    funext fun t => (plateauPrim_hasDerivAt a b η t).deriv
  rw [this]
  exact plateau_contDiff a b η

lemma plateauPrim_sub (a b η t t' : ℝ) :
    plateauPrim a b η t' - plateauPrim a b η t = ∫ s in t..t', plateau a b η s := by
  unfold plateauPrim
  rw [intervalIntegral.integral_interval_sub_left]
  · exact (plateau_continuous a b η).intervalIntegrable _ _
  · exact (plateau_continuous a b η).intervalIntegrable _ _

lemma plateauPrim_mono (a b η : ℝ) : Monotone (plateauPrim a b η) := by
  intro t t' htt'
  have := plateauPrim_sub a b η t t'
  have h0 : 0 ≤ ∫ s in t..t', plateau a b η s :=
    intervalIntegral.integral_nonneg htt' (fun s _ => plateau_nonneg a b η s)
  linarith

lemma plateauPrim_lipschitz (a b η t t' : ℝ) :
    |plateauPrim a b η t' - plateauPrim a b η t| ≤ |t' - t| := by
  rw [plateauPrim_sub]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := t) (b := t') (C := 1)
    (f := plateau a b η) (fun s _ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (plateau_nonneg a b η s)]
      exact plateau_le_one a b η s)
  simpa [Real.norm_eq_abs] using this

lemma plateauPrim_eq_zero {a b η t : ℝ} (hη : 0 < η) (ht : t ≤ a) : plateauPrim a b η t = 0 := by
  unfold plateauPrim
  rw [intervalIntegral.integral_symm, neg_eq_zero]
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
  · simp
  · intro s hs
    rw [uIcc_of_le ht] at hs
    exact plateau_eq_zero_of_le hη hs.2

lemma plateauPrim_eq_top {a b η t : ℝ} (hη : 0 < η) (ht : b ≤ t) :
    plateauPrim a b η t = plateauPrim a b η b := by
  have h := plateauPrim_sub a b η b t
  have : ∫ s in b..t, plateau a b η s = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
    · simp
    · intro s hs
      rw [uIcc_of_le ht] at hs
      exact plateau_eq_zero_of_ge hη hs.1
  linarith

lemma plateauPrim_top_ge {a b η : ℝ} (hη : 0 < η) (hab : a + 2 * η ≤ b) :
    b - a - 2 * η ≤ plateauPrim a b η b := by
  have h1 := plateauPrim_sub a b η a (a + η)
  have h2 := plateauPrim_sub a b η (a + η) (b - η)
  have h3 := plateauPrim_sub a b η (b - η) b
  have e0 : plateauPrim a b η a = 0 := plateauPrim_eq_zero hη le_rfl
  have i1 : 0 ≤ ∫ s in a..(a + η), plateau a b η s :=
    intervalIntegral.integral_nonneg (by linarith) (fun s _ => plateau_nonneg a b η s)
  have i3 : 0 ≤ ∫ s in (b - η)..b, plateau a b η s :=
    intervalIntegral.integral_nonneg (by linarith) (fun s _ => plateau_nonneg a b η s)
  have i2 : ∫ s in (a + η)..(b - η), plateau a b η s = b - η - (a + η) := by
    rw [intervalIntegral.integral_congr (g := fun _ => (1 : ℝ))]
    · simp
    · intro s hs
      rw [uIcc_of_le (by linarith)] at hs
      exact plateau_eq_one hη hs.1 hs.2
  linarith

/-- The smooth step: `1` on `(-∞, a]`, `0` on `[b, ∞)`. -/
def smoothStep (a b : ℝ) (t : ℝ) : ℝ :=
  1 - plateauPrim a b ((b - a) / 20) t / plateauPrim a b ((b - a) / 20) b

section Step

variable {a b : ℝ}

lemma smoothStep_top_pos (hab : a < b) :
    9 / 10 * (b - a) ≤ plateauPrim a b ((b - a) / 20) b := by
  have := plateauPrim_top_ge (a := a) (b := b) (η := (b - a) / 20) (by linarith) (by linarith)
  linarith

lemma smoothStep_contDiff (a b : ℝ) : ContDiff ℝ ∞ (smoothStep a b) := by
  unfold smoothStep
  exact contDiff_const.sub ((plateauPrim_contDiff _ _ _).div_const _)

lemma smoothStep_eq_one (hab : a < b) {t : ℝ} (ht : t ≤ a) : smoothStep a b t = 1 := by
  unfold smoothStep
  rw [plateauPrim_eq_zero (by linarith) ht]
  simp

lemma smoothStep_eq_zero (hab : a < b) {t : ℝ} (ht : b ≤ t) : smoothStep a b t = 0 := by
  have hP := smoothStep_top_pos hab
  unfold smoothStep
  rw [plateauPrim_eq_top (by linarith) ht, div_self (by nlinarith)]
  simp

lemma smoothStep_mem (hab : a < b) (t : ℝ) : 0 ≤ smoothStep a b t ∧ smoothStep a b t ≤ 1 := by
  have hP := smoothStep_top_pos hab
  have hPpos : 0 < plateauPrim a b ((b - a) / 20) b := by nlinarith
  have e0 : plateauPrim a b ((b - a) / 20) a = 0 := plateauPrim_eq_zero (by linarith) le_rfl
  have lo : 0 ≤ plateauPrim a b ((b - a) / 20) t := by
    rcases le_total t a with h | h
    · rw [plateauPrim_eq_zero (by linarith) h]
    · rw [← e0]; exact plateauPrim_mono _ _ _ h
  have hi : plateauPrim a b ((b - a) / 20) t ≤ plateauPrim a b ((b - a) / 20) b := by
    rcases le_total t b with h | h
    · exact plateauPrim_mono _ _ _ h
    · rw [plateauPrim_eq_top (by linarith) h]
  unfold smoothStep
  constructor
  · rw [sub_nonneg, div_le_one hPpos]; exact hi
  · have : 0 ≤ plateauPrim a b ((b - a) / 20) t / plateauPrim a b ((b - a) / 20) b :=
      div_nonneg lo hPpos.le
    linarith

lemma smoothStep_lipschitz (hab : a < b) (t t' : ℝ) :
    |smoothStep a b t - smoothStep a b t'| ≤ 10 / 9 / (b - a) * |t - t'| := by
  have hP := smoothStep_top_pos hab
  have hPpos : 0 < plateauPrim a b ((b - a) / 20) b := by nlinarith
  unfold smoothStep
  have e : 1 - plateauPrim a b ((b - a) / 20) t / plateauPrim a b ((b - a) / 20) b -
      (1 - plateauPrim a b ((b - a) / 20) t' / plateauPrim a b ((b - a) / 20) b) =
      (plateauPrim a b ((b - a) / 20) t' - plateauPrim a b ((b - a) / 20) t) /
        plateauPrim a b ((b - a) / 20) b := by
    field_simp; ring
  rw [e, abs_div, abs_of_pos hPpos, div_le_iff₀ hPpos]
  have hl := plateauPrim_lipschitz a b ((b - a) / 20) t t'
  rw [abs_sub_comm t' t] at hl
  have hba : 0 < b - a := by linarith
  calc |plateauPrim a b ((b - a) / 20) t' - plateauPrim a b ((b - a) / 20) t|
      ≤ |t - t'| := hl
    _ ≤ 10 / 9 / (b - a) * |t - t'| * plateauPrim a b ((b - a) / 20) b := by
      have : 1 ≤ 10 / 9 / (b - a) * plateauPrim a b ((b - a) / 20) b := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hba]; nlinarith
      nlinarith [abs_nonneg (t - t')]

end Step

/-! ## Radial bumps in an inner product space -/

section Radial

variable {F : Type*} [NormedAddCommGroup F]

/-- The radial bump `p ↦ smoothStep a b ‖p - p₀‖`. -/
def radialBump (a b : ℝ) (p₀ : F) (p : F) : ℝ := smoothStep a b ‖p - p₀‖

variable {a b : ℝ} {p₀ : F}

lemma radialBump_contDiff [InnerProductSpace ℝ F] (ha : 0 < a) (hab : a < b) (p₀ : F) :
    ContDiff ℝ ∞ (radialBump a b p₀) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  by_cases hp : p = p₀
  · subst hp
    have hev : radialBump a b p =ᶠ[𝓝 p] fun _ => (1 : ℝ) := by
      have hb : ball p a ∈ 𝓝 p := ball_mem_nhds p ha
      filter_upwards [hb] with q hq
      rw [mem_ball, dist_eq_norm] at hq
      exact smoothStep_eq_one hab hq.le
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · have hne : p - p₀ ≠ 0 := sub_ne_zero.2 hp
    unfold radialBump
    exact (smoothStep_contDiff a b).contDiffAt.comp p
      ((contDiffAt_norm ℝ hne).comp p (contDiffAt_id.sub contDiffAt_const))

lemma radialBump_mem (hab : a < b) (p : F) :
    0 ≤ radialBump a b p₀ p ∧ radialBump a b p₀ p ≤ 1 := smoothStep_mem hab _

lemma radialBump_eq_one (hab : a < b) {p : F} (hp : ‖p - p₀‖ ≤ a) : radialBump a b p₀ p = 1 :=
  smoothStep_eq_one hab hp

lemma radialBump_eq_zero (hab : a < b) {p : F} (hp : b ≤ ‖p - p₀‖) : radialBump a b p₀ p = 0 :=
  smoothStep_eq_zero hab hp

lemma radialBump_lipschitz (hab : a < b) (p q : F) :
    |radialBump a b p₀ p - radialBump a b p₀ q| ≤ 10 / 9 / (b - a) * ‖p - q‖ := by
  refine (smoothStep_lipschitz hab _ _).trans ?_
  have hc : 0 ≤ 10 / 9 / (b - a) := div_nonneg (by norm_num) (by linarith)
  gcongr
  have := abs_norm_sub_norm_le (p - p₀) (q - p₀)
  simpa using this

lemma radialBump_lipschitzWith (hab : a < b) :
    LipschitzWith (Real.toNNReal (10 / 9 / (b - a))) (radialBump a b p₀) := by
  refine LipschitzWith.of_dist_le_mul fun p q => ?_
  rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ (div_nonneg (by norm_num) (by linarith))]
  exact radialBump_lipschitz hab p q

lemma radialBump_support_subset (hab : a < b) :
    Function.support (radialBump a b p₀) ⊆ ball p₀ b := by
  intro p hp
  rw [mem_ball, dist_eq_norm]
  by_contra h
  exact hp (radialBump_eq_zero hab (not_lt.1 h))

lemma radialBump_tsupport_subset (hab : a < b) :
    tsupport (radialBump a b p₀) ⊆ closedBall p₀ b :=
  closure_minimal ((radialBump_support_subset hab).trans ball_subset_closedBall) isClosed_closedBall

lemma norm_fderiv_radialBump_le [NormedSpace ℝ F] (hab : a < b) (p : F) :
    ‖fderiv ℝ (radialBump a b p₀) p‖ ≤ 10 / 9 / (b - a) := by
  have := norm_fderiv_le_of_lipschitz ℝ (x₀ := p) (radialBump_lipschitzWith (p₀ := p₀) hab)
  rwa [Real.coe_toNNReal _ (div_nonneg (by norm_num) (by linarith))] at this

end Radial

end RenormalisationCLT.Manifold
