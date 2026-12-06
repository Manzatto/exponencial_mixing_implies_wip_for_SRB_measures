import RenormalisationCLT.Pesin.Maldonado.ScaleConditions
import RenormalisationCLT.Pesin.Maldonado.Proofs.GoodBoxesRectangles

open Filter Topology MeasureTheory

namespace RenormalisationCLT.Pesin.Maldonado

/-- At the scales of the good boxes, the stable width eventually dominates
the square of the unstable width. -/
theorem eventually_sq_le_stable_width {γ : ℝ} (hγ : γ ≤ 1) {l r ξ : ℕ → ℝ}
    (hs : BoxScales γ l r ξ) : ∀ᶠ n in atTop, (ξ n) ^ 2 ≤ r n := by
  obtain ⟨hpos, hξ, hξl, hlr, _⟩ := hs
  filter_upwards [hξ.eventually_lt_const one_pos, hξl.eventually_lt_const one_pos,
    hlr.eventually_lt_const one_pos] with n hn h₁ h₂
  have hpow := Real.rpow_le_rpow_of_exponent_ge (hpos n).2.2 hn.le
    (show 1 + γ ≤ 2 by linarith)
  rw [Real.rpow_two] at hpow
  exact hpow.trans (((div_lt_one (hpos n).1).mp h₁).le.trans
    ((div_lt_one (hpos n).2.1).mp h₂).le)

/-- The volume of a normalized coordinate rectangle at these scales is
bounded below by a dimensional constant times the power used for (P2). -/
theorem volume_chartCube_prod_lower {du ds : ℕ}
    (c : EuclideanSpace ℝ (Fin du) × EuclideanSpace ℝ (Fin ds)) {ξ r : ℝ}
    (hξ : 0 < ξ) (hξ₁ : ξ ≤ 1) (hr : ξ ^ 2 ≤ r) :
    ((2 / Real.sqrt (du + 1)) ^ du * (2 / Real.sqrt (ds + 1)) ^ ds) *
        ξ ^ (2 * (du + ds)) ≤
      volume.real (chartCube c.1 ξ ×ˢ chartCube c.2 r) := by
  have hr₀ : 0 ≤ r := (sq_nonneg ξ).trans hr
  have hU : 0 < Real.sqrt (du + 1 : ℝ) := Real.sqrt_pos.2 (by positivity)
  have hS : 0 < Real.sqrt (ds + 1 : ℝ) := Real.sqrt_pos.2 (by positivity)
  change _ ≤ volume.real (euclideanCube c.1 (ξ / Real.sqrt (Fintype.card (Fin du) + 1)) ×ˢ
    euclideanCube c.2 (r / Real.sqrt (Fintype.card (Fin ds) + 1)))
  simp only [Fintype.card_fin]
  rw [← euclideanRectangle, volume_real_euclideanRectangle _ (div_nonneg hξ.le hU.le)
    (div_nonneg hr₀ hS.le), show 2 * (du + ds) = 2 * du + 2 * ds by omega, pow_add]
  have hu : (2 / Real.sqrt (du + 1) * ξ ^ 2) ≤ 2 * (ξ / Real.sqrt (du + 1)) := by
    calc
      _ = 2 * (ξ ^ 2 / Real.sqrt (du + 1)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (by nlinarith [mul_nonneg hξ.le (sub_nonneg.mpr hξ₁)]) hU.le)
        two_pos.le
  have hs : (2 / Real.sqrt (ds + 1) * ξ ^ 2) ≤ 2 * (r / Real.sqrt (ds + 1)) := by
    calc
      _ = 2 * (ξ ^ 2 / Real.sqrt (ds + 1)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hr hS.le) two_pos.le
  rw [pow_mul, pow_mul, mul_mul_mul_comm, ← mul_pow, ← mul_pow]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) hu _) (pow_le_pow_left₀ (by positivity) hs _)
    (by positivity) (by positivity)

/-- A coarse cell of size `√ξ` has transition error
`O(ξ^(α/2))`. Its displacement on a fine cell of width `O(ξ)` fits
inside the boundary margin whenever `γ ≤ α/2`. -/
theorem eventually_affine_fine_cell_error {α γ B L W : ℝ} {l r ξ : ℕ → ℝ}
    (hγ : 0 < γ) (hγα : γ ≤ α / 2) (hB : 0 ≤ B) (hL : 0 ≤ L)
    (hs : BoxScales γ l r ξ) :
    ∀ᶠ n in atTop, ∀ d ∈ Set.Icc 0 (L * Real.sqrt (ξ n)), ∀ w ∈ Set.Icc 0 (W * ξ n),
      B * d ^ α ≤ 1 / 2 ∧ 2 * (B * d ^ α) * w ≤ l n := by
  let A := B * L ^ α
  have hA : 0 ≤ A := mul_nonneg hB (Real.rpow_nonneg hL _)
  have hα : 0 ≤ α := by linarith
  have hA0 : Tendsto (fun n => A * (ξ n) ^ γ) atTop (𝓝 0) := by
    have hγ0 := (Real.continuous_rpow_const hγ.le).continuousAt (x := (0 : ℝ))
    have h := (hγ0.tendsto.comp hs.2.1).const_mul A
    simpa only [Function.comp_apply, Real.zero_rpow hγ.ne', mul_zero] using h
  have hW0 : Tendsto (fun n => (2 * A * W) * ((ξ n) ^ (1 + γ) / l n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hs.2.2.1.const_mul (2 * A * W)
  filter_upwards [hs.2.1.eventually_lt_const one_pos, hA0.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2),
    hW0.eventually_lt_const one_pos] with n hn hAhalf hWidth
  intro d hd w hw
  have hξ := (hs.1 n).2.2
  have hD : B * d ^ α ≤ A * (ξ n) ^ γ := by
    have h := Real.rpow_le_rpow hd.1 hd.2 hα
    rw [Real.mul_rpow hL (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
      ← Real.rpow_mul hξ.le, show 1 / 2 * α = α / 2 by ring] at h
    exact (mul_le_mul_of_nonneg_left h hB).trans (by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hξ hn.le hγα) hA)
  refine ⟨hD.trans hAhalf.le, ?_⟩
  rw [← mul_div_assoc, div_lt_one (hs.1 n).1, Real.rpow_add hξ, Real.rpow_one] at hWidth
  calc
    _ ≤ 2 * (A * (ξ n) ^ γ) * (W * ξ n) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hD (by norm_num)) hw.2 hw.1 (by positivity)
    _ = (2 * A * W) * (ξ n * (ξ n) ^ γ) := by ring
    _ ≤ _ := hWidth.le

/-- The stable and unstable half-widths used in the fine grid meet all the
strict comparisons required by recentering, and the normalized boundary
loss in the shifting argument goes to zero. -/
theorem eventually_fine_grid_widths {du ds : ℕ} {γ : ℝ} {l r ξ : ℕ → ℝ}
    (hs : BoxScales γ l r ξ) :
    let A := Real.sqrt (du + 1)
    let B := Real.sqrt (ds + 1)
    let u (n : ℕ) := ξ n / A
    let v (n : ℕ) := r n / B
    let uf (n : ℕ) := u n + 10 * l n
    let vf (n : ℕ) := v n + 10 * l n
    (∀ᶠ n in atTop, 20 * l n < v n ∧ v n ≤ u n ∧ r n ≤ ξ n ∧
      A * uf n ≤ (4 / 3) * ξ n ∧ B * vf n ≤ (4 / 3) * ξ n ∧
      30 * l n + 2 * Real.sqrt ((max du ds : ℕ) + 1) * uf n ≤
        (30 + (8 / 3) * Real.sqrt ((max du ds : ℕ) + 1) / A) * ξ n) ∧
    Tendsto (fun n => du * (30 * l n / (uf n - 30 * l n)) +
      ds * (30 * l n / (vf n - 30 * l n))) atTop (𝓝 0) := by
  let A := Real.sqrt (du + 1)
  let B := Real.sqrt (ds + 1)
  let D := Real.sqrt ((max du ds : ℕ) + 1)
  let u (n : ℕ) := ξ n / A
  let v (n : ℕ) := r n / B
  let uf (n : ℕ) := u n + 10 * l n
  let vf (n : ℕ) := v n + 10 * l n
  have hA : 0 < A := Real.sqrt_pos.2 (by positivity)
  have hB : 0 < B := Real.sqrt_pos.2 (by positivity)
  have hD : 0 ≤ D := Real.sqrt_nonneg _
  have hlξ : SmallO l ξ := by
    have h := hs.2.2.2.1.mul hs.2.2.2.2
    simp only [mul_zero] at h
    refine h.congr fun n => ?_
    field_simp [ne_of_gt (hs.1 n).2.1, ne_of_gt (hs.1 n).2.2]
  have flu : Tendsto (fun n => l n / u n) atTop (𝓝 0) := by
    simpa only [u, div_div_eq_mul_div, mul_div_assoc, mul_comm (l _), mul_zero] using hlξ.const_mul A
  have flv : Tendsto (fun n => l n / v n) atTop (𝓝 0) := by
    simpa only [v, div_div_eq_mul_div, mul_div_assoc, mul_comm (l _), mul_zero] using hs.2.2.2.1.const_mul B
  have h30 {a : ℕ → ℝ} (ha₀ : ∀ n, 0 < a n)
      (ha : Tendsto (fun n => l n / a n) atTop (𝓝 0)) :
      Tendsto (fun n => 30 * l n / (a n + 10 * l n - 30 * l n)) atTop (𝓝 0) := by
    have hnum : Tendsto (fun n => 30 * (l n / a n)) atTop (𝓝 0) := by
      simpa only [mul_zero] using ha.const_mul 30
    have hden : Tendsto (fun n => 1 - 20 * (l n / a n)) atTop (𝓝 1) := by
      simpa only [mul_zero, sub_zero] using tendsto_const_nhds.sub (ha.const_mul 20)
    have hquot := hnum.div hden one_ne_zero
    rw [zero_div] at hquot
    refine hquot.congr fun n => ?_
    change (30 * (l n / a n)) / (1 - 20 * (l n / a n)) =
      30 * l n / (a n + 10 * l n - 30 * l n)
    rw [← mul_div_assoc, ← mul_div_assoc, one_sub_div (ha₀ n).ne',
      div_div_div_cancel_right₀ (ha₀ n).ne',
      show a n + 10 * l n - 30 * l n = a n - 20 * l n by ring]
  have huf : Tendsto (fun n => du * (30 * l n / (uf n - 30 * l n))) atTop (𝓝 0) := by
    simpa only [uf, mul_zero] using (h30 (a := u) (fun n => div_pos (hs.1 n).2.2 hA) flu).const_mul (du : ℝ)
  have hvf : Tendsto (fun n => ds * (30 * l n / (vf n - 30 * l n))) atTop (𝓝 0) := by
    simpa only [vf, mul_zero] using (h30 (a := v) (fun n => div_pos (hs.1 n).2.1 hB) flv).const_mul (ds : ℝ)
  refine ⟨?_, by simpa only [zero_add] using huf.add hvf⟩
  filter_upwards [flv.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 20),
    hs.2.2.2.2.eventually_lt_const (div_pos hB hA),
    hs.2.2.2.2.eventually_lt_const one_pos,
    flu.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 30),
    flv.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 30),
    hlξ.eventually_lt_const one_pos] with n hLv hRu hRξ hLu30 hLv30 hLξ
  obtain ⟨hl, hr, hξ⟩ := hs.1 n
  have hu₀ : 0 < u n := div_pos hξ hA
  have hv₀ : 0 < v n := div_pos hr hB
  have h₁ : 20 * l n < v n := by
    have h := (div_lt_iff₀ hv₀).mp hLv
    linarith
  have h₂ : v n ≤ u n := by
    have h := (div_lt_div_iff₀ hξ hA).mp hRu
    dsimp [u, v]
    exact (div_le_div_iff₀ hB hA).mpr (by simpa only [mul_comm B] using h.le)
  have h₃ := ((div_lt_one hξ).mp hRξ).le
  have hEqU : A * u n = ξ n := by dsimp [u]; field_simp
  have hEqV : B * v n = r n := by dsimp [v]; field_simp
  have huF : A * uf n ≤ (4 / 3) * ξ n := by
    have h := mul_le_mul_of_nonneg_left ((div_lt_iff₀ hu₀).mp hLu30).le hA.le
    dsimp only [uf]
    rw [mul_add, hEqU]
    nlinarith only [h, hEqU]
  have hvF : B * vf n ≤ (4 / 3) * ξ n := by
    have h := mul_le_mul_of_nonneg_left ((div_lt_iff₀ hv₀).mp hLv30).le hB.le
    dsimp only [vf]
    rw [mul_add, hEqV]
    nlinarith only [h, hEqV, h₃]
  refine ⟨h₁, h₂, h₃, huF, hvF, ?_⟩
  change 30 * l n + 2 * D * uf n ≤ (30 + (8 / 3) * D / A) * ξ n
  have hu' : uf n ≤ ((4 / 3) * ξ n) / A :=
    (le_div_iff₀ hA).mpr (by rwa [mul_comm])
  have hO := mul_le_mul_of_nonneg_left hu' (mul_nonneg two_pos.le hD)
  have hL := ((div_lt_one hξ).mp hLξ).le
  nlinarith only [hO, hL, show 2 * D * ((4 / 3 * ξ n) / A) = (8 / 3 * D / A) * ξ n by ring]

/-- In the coarse grid the shift error vanishes when its boundary width
is a fixed multiple of the fine unstable width. -/
theorem tendsto_coarse_grid_band_ratio {ξ : ℕ → ℝ} {K : ℝ}
    (hξ : ∀ n, 0 < ξ n) (hlim : Tendsto ξ atTop (𝓝 0)) :
    (∀ᶠ n in atTop, K * ξ n < Real.sqrt (ξ n)) ∧
    Tendsto (fun n => (K * ξ n) / (Real.sqrt (ξ n) - K * ξ n)) atTop (𝓝 0) := by
  have hsqrt n := Real.sqrt_pos.mpr (hξ n)
  have hR : Tendsto (fun n => Real.sqrt (ξ n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hlim
  have hDiv (n : ℕ) : K * ξ n / Real.sqrt (ξ n) = K * Real.sqrt (ξ n) := by
    apply (div_eq_iff (hsqrt n).ne').mpr
    rw [mul_assoc, Real.mul_self_sqrt (hξ n).le]
  have hdiv : Tendsto (fun n => K * ξ n / Real.sqrt (ξ n)) atTop (𝓝 0) := by
    simpa only [hDiv, mul_zero] using hR.const_mul K
  refine ⟨(hdiv.eventually_lt_const one_pos).mono fun n hn => (div_lt_one (hsqrt n)).mp hn, ?_⟩
  have hOne : Tendsto (fun n => 1 - K * ξ n / Real.sqrt (ξ n)) atTop (𝓝 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hdiv
  have hquot := hdiv.div hOne one_ne_zero
  rw [zero_div] at hquot
  exact hquot.congr fun n => by
    change (K * ξ n / Real.sqrt (ξ n)) / (1 - K * ξ n / Real.sqrt (ξ n)) = _
    rw [one_sub_div (hsqrt n).ne', div_div_div_cancel_right₀ (hsqrt n).ne']

end RenormalisationCLT.Pesin.Maldonado
