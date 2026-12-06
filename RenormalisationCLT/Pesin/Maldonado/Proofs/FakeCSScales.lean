import RenormalisationCLT.Pesin.Maldonado.FakeCSData

/-! Consequences of the scale conditions used to fit fake leaves inside chart domains. -/

open Filter Topology
open scoped Topology

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado

private theorem smallO_trans_of_pos {a b c : ℕ → ℝ} (hb : ∀ n, 0 < b n)
    (hc : ∀ n, 0 < c n) (hab : SmallO a b) (hbc : SmallO b c) : SmallO a c := by
  unfold SmallO at *
  have h := hab.mul hbc
  rw [zero_mul] at h
  convert h using 1
  ext n
  field_simp [(hb n).ne', (hc n).ne']

/-- The initial box scale remains smaller than the next chart's guaranteed radius
even after the subexponential growth allowed in the centre-stable direction. -/
theorem FakeCSScales.smallO_source_box_exp {β₀ γ δ : ℝ} {d : ℕ}
    {l r ξ lb rb ξb : ℕ → ℝ} (h : FakeCSScales β₀ γ δ d l r ξ lb rb ξb)
    (hγ : 0 ≤ γ) :
    SmallO ξ (fun n => Real.exp (-((δ + 2 * Real.sqrt δ) * n))) := by
  rcases h with ⟨_, hBoxb, _, _, _, hBridge, hEnd⟩
  have hξb (n : ℕ) : 0 < ξb n := (hBoxb.1 n).2.2
  have hξb1 : ∀ᶠ n : ℕ in atTop, ξb n ≤ 1 :=
    (hBoxb.2.1.eventually_lt_const zero_lt_one).mono fun _ hn => hn.le
  have hBase : SmallO (fun n => ξb n ^ (1 + γ)) (fun n => Real.exp (-(δ * n))) := by
    unfold SmallO at hEnd ⊢
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hEnd
      (Eventually.of_forall (fun n => div_nonneg (Real.rpow_nonneg (hξb n).le _) (Real.exp_pos _).le)) ?_
    filter_upwards [hξb1] with n hn
    refine div_le_div_of_nonneg_right ?_ (Real.exp_pos _).le
    calc
      _ ≤ ξb n ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge (hξb n) hn (le_add_of_nonneg_right hγ)
      _ = _ := Real.rpow_one _
  have hFar : SmallO (fun n => Real.exp (2 * Real.sqrt δ * n) * ξ n)
      (fun n => Real.exp (-(δ * n))) :=
    smallO_trans_of_pos (fun n => Real.rpow_pos_of_pos (hξb n) _)
      (fun _ => Real.exp_pos _) hBridge hBase
  unfold SmallO at *
  convert hFar using 1
  ext n
  rw [div_eq_mul_inv, div_eq_mul_inv, ← Real.exp_neg, ← Real.exp_neg]
  rw [neg_neg, neg_neg, add_mul, Real.exp_add]
  ring

/-- The centre-stable widths satisfy the same comparison. -/
theorem FakeCSScales.smallO_width_exp {β₀ γ δ : ℝ} {d : ℕ}
    {l r ξ lb rb ξb : ℕ → ℝ} (h : FakeCSScales β₀ γ δ d l r ξ lb rb ξb)
    (hγ : 0 ≤ γ) :
    SmallO r (fun n => Real.exp (-((δ + 2 * Real.sqrt δ) * n))) :=
  smallO_trans_of_pos (fun n => (h.1.1 n).2.2) (fun _ => Real.exp_pos _)
    h.1.2.2.2.2 (h.smallO_source_box_exp hγ)

theorem FakeCSScales.smallO_width_chart {β₀ γ δ : ℝ} {d : ℕ}
    {l r ξ lb rb ξb : ℕ → ℝ} (h : FakeCSScales β₀ γ δ d l r ξ lb rb ξb)
    (hγ : 0 ≤ γ) :
    SmallO r (fun n => Real.exp (-(n * (δ + Real.sqrt δ)))) := by
  have hStrong := h.smallO_width_exp hγ
  unfold SmallO at *
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hStrong
    (Eventually.of_forall (fun n => div_nonneg (h.1.1 n).2.1.le (Real.exp_pos _).le)) ?_
  refine Eventually.of_forall fun n => div_le_div_of_nonneg_left (h.1.1 n).2.1.le (Real.exp_pos _) ?_
  apply Real.exp_le_exp.mpr
  rw [mul_comm (n : ℝ)]
  exact neg_le_neg (mul_le_mul_of_nonneg_right (by linarith [Real.sqrt_nonneg δ]) (Nat.cast_nonneg n))

theorem FakeCSScales.smallO_source_box_chart {β₀ γ δ : ℝ} {d : ℕ}
    {l r ξ lb rb ξb : ℕ → ℝ} (h : FakeCSScales β₀ γ δ d l r ξ lb rb ξb)
    (hγ : 0 ≤ γ) :
    SmallO ξ (fun n => Real.exp (-(n * (δ + Real.sqrt δ)))) := by
  have hStrong := h.smallO_source_box_exp hγ
  unfold SmallO at *
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hStrong
    (Eventually.of_forall (fun n => div_nonneg (h.1.1 n).2.2.le (Real.exp_pos _).le)) ?_
  refine Eventually.of_forall fun n => div_le_div_of_nonneg_left (h.1.1 n).2.2.le (Real.exp_pos _) ?_
  apply Real.exp_le_exp.mpr
  rw [mul_comm (n : ℝ)]
  exact neg_le_neg (mul_le_mul_of_nonneg_right (by linarith [Real.sqrt_nonneg δ]) (Nat.cast_nonneg n))

theorem SmallO.const_mul_real {a b : ℕ → ℝ} (h : SmallO a b) (c : ℝ) :
    SmallO (fun n => c * a n) b := by
  unfold SmallO at h ⊢
  simpa only [mul_div_assoc, mul_zero] using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => c) atTop (𝓝 c)).mul h

theorem BoxScales.eventually_width_le_radius {γ : ℝ} {l r ξ : ℕ → ℝ}
    (h : BoxScales γ l r ξ) : ∀ᶠ n in atTop, r n ≤ ξ n := by
  have hSmall := h.2.2.2.2
  unfold SmallO at hSmall
  exact (hSmall.eventually_lt_const zero_lt_one).mono fun n hn => by
    rw [div_lt_iff₀ (h.1 n).2.2, one_mul] at hn
    exact hn.le

/-- Both the subexponential displacement in the stable direction and the
variation of a terminal plaque fit within the terminal core margin. -/
theorem FakeCSScales.eventually_terminal_margin {β₀ γ δ A K : ℝ} {d : ℕ}
    {l r ξ lb rb ξb : ℕ → ℝ} (h : FakeCSScales β₀ γ δ d l r ξ lb rb ξb) :
    ∀ᶠ n : ℕ in atTop, A * Real.exp (2 * Real.sqrt δ * n) * r n +
      K * ξb n ^ (1 + γ) < lb n := by
  have hWidth : SmallO (fun n => Real.exp (2 * Real.sqrt δ * n) * ξ n) lb :=
    smallO_trans_of_pos (fun n => Real.rpow_pos_of_pos (h.2.1.1 n).2.2 _) (fun n => (h.2.1.1 n).1)
      h.2.2.2.2.2.1 h.2.1.2.2.1
  have hWidth' : SmallO (fun n => Real.exp (2 * Real.sqrt δ * n) * r n) lb := by
    unfold SmallO at hWidth ⊢
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hWidth
      (Eventually.of_forall (fun n => div_nonneg (by positivity [(h.1.1 n).2.1]) (h.2.1.1 n).1.le)) ?_
    exact h.1.eventually_width_le_radius.mono fun n hn =>
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hn (Real.exp_pos _).le) (h.2.1.1 n).1.le
  have hFirst := hWidth'.const_mul_real A
  have hSecond := h.2.1.2.2.1.const_mul_real K
  unfold SmallO at hFirst hSecond
  have hSum : Tendsto (fun n : ℕ => (A * Real.exp (2 * Real.sqrt δ * n) * r n +
      K * ξb n ^ (1 + γ)) / lb n) atTop (𝓝 0) := by
    simpa only [add_div, zero_add, mul_assoc] using hFirst.add hSecond
  exact (hSum.eventually_lt_const zero_lt_one).mono fun n hn => by
    rwa [div_lt_iff₀ (h.2.1.1 n).1, one_mul] at hn

/-- The source horizontal margin accommodates the pullback of an anchor and
the graph variation everywhere in the source stable cube. -/
theorem BoxScales.eventually_horizontal_margin {γ A m : ℝ} {l r ξ : ℕ → ℝ}
    (h : BoxScales γ l r ξ) (hm : 0 < m) :
    ∀ᶠ n in atTop, l n + A * r n ≤ m * ξ n := by
  have hL := smallO_trans_of_pos (fun n => (h.1 n).2.1) (fun n => (h.1 n).2.2) h.2.2.2.1 h.2.2.2.2
  have hR := h.2.2.2.2.const_mul_real A
  unfold SmallO at hL hR
  have hSum : Tendsto (fun n => (l n + A * r n) / ξ n) atTop (𝓝 0) := by
    simpa only [add_div, zero_add] using hL.add hR
  exact (hSum.eventually_lt_const hm).mono fun n hn =>
    le_of_lt ((div_lt_iff₀ (h.1 n).2.2).mp hn)

/-- The scale multiplying the orbit separation exponential in the Jacobian
bound goes to zero. -/
theorem FakeCSScales.tendsto_width_mul_exp {β₀ γ δ : ℝ} {d : ℕ}
    {l r ξ lb rb ξb : ℕ → ℝ} (h : FakeCSScales β₀ γ δ d l r ξ lb rb ξb)
    (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) :
    Tendsto (fun n : ℕ => r n * Real.exp (2 * Real.sqrt δ * n)) atTop (𝓝 0) := by
  have hStrong := h.smallO_width_exp hγ
  unfold SmallO at hStrong
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hStrong
    (Eventually.of_forall (fun n => mul_nonneg (h.1.1 n).2.1.le (Real.exp_pos _).le)) ?_
  refine Eventually.of_forall fun n => ?_
  rw [div_eq_mul_inv, ← Real.exp_neg, neg_neg]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left hδ) (Nat.cast_nonneg n))) (h.1.1 n).2.1.le

end RenormalisationCLT.Pesin.Maldonado
