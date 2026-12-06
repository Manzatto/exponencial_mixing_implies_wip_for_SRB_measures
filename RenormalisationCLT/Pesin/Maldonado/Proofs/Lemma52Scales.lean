import RenormalisationCLT.Pesin.Maldonado.ScaleConditions
import RenormalisationCLT.Pesin.Maldonado.Proofs.Lemma52EffectiveBounds

/-! Scalar scale choices for the two applications of the good-box estimates. -/

open Set Filter Topology

noncomputable section

set_option maxRecDepth 16384

namespace RenormalisationCLT.Pesin.Maldonado

attribute [local irreducible] deltaOf

private def exponentialScale (a : ℝ) (n : ℕ) : ℝ := Real.exp (-(a * n))

private theorem exponentialScale_pos (a : ℝ) (n : ℕ) : 0 < exponentialScale a n :=
  Real.exp_pos _

private theorem exponentialScale_tendsto {a : ℝ} (ha : 0 < a) :
    Tendsto (exponentialScale a) atTop (𝓝 0) :=
  Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop.const_mul_atTop ha)

private theorem smallO_exponentialScale {a b : ℝ} (h : a < b) :
    SmallO (exponentialScale b) (exponentialScale a) := by
  unfold SmallO
  convert exponentialScale_tendsto (sub_pos.mpr h) using 1
  funext n
  rw [exponentialScale, exponentialScale, exponentialScale, ← Real.exp_sub]
  congr 1
  ring

/-- Reducing an arbitrary input scale by an exponential cap preserves the mixing
condition as long as the cap has a rate strictly below the mixing threshold. -/
theorem smallO_min_exp_scale {ξ : ℕ → ℝ} (hξ : ∀ n, 0 < ξ n) {a b : ℝ}
    (hab : a < b) (hMix : SmallO (fun n => Real.exp (-(b * n))) ξ) :
    SmallO (fun n => Real.exp (-(b * n))) (fun n => min (ξ n) (Real.exp (-(a * n)))) := by
  have hCap := smallO_exponentialScale hab
  unfold SmallO at *
  have hMax := hMix.max hCap
  rw [max_self] at hMax
  convert hMax using 1
  funext n
  change exponentialScale b n / min (ξ n) (exponentialScale a n) =
    max (exponentialScale b n / ξ n) (exponentialScale b n / exponentialScale a n)
  rcases le_total (ξ n) (exponentialScale a n) with hn | hn
  · rw [min_eq_left hn, max_eq_left (div_le_div_of_nonneg_left (exponentialScale_pos b n).le (hξ n) hn)]
  · rw [min_eq_right hn, max_eq_right
      (div_le_div_of_nonneg_left (exponentialScale_pos b n).le (exponentialScale_pos a n) hn)]

/-- The mixing condition measured with the power `p` follows by taking the
`p`-th power of the ratio for the rate divided by `p`. -/
theorem smallO_exp_scale_pow {ξ : ℕ → ℝ}
    {p : ℕ} (hp : p ≠ 0) {b : ℝ}
    (h : SmallO (fun n => Real.exp (-(b * n))) ξ) :
    SmallO (fun n => Real.exp (-((p : ℝ) * b * n))) (fun n => ξ n ^ p) := by
  unfold SmallO at *
  have hPow := h.pow p
  rw [zero_pow hp] at hPow
  have hEq (n : ℕ) : (Real.exp (-(b * n)) / ξ n) ^ p =
      Real.exp (-((p : ℝ) * b * n)) / ξ n ^ p := by
    rw [div_pow, ← Real.exp_nat_mul]
    congr 2
    ring
  exact hPow.congr hEq

private theorem tendsto_ratio_by_nonneg_squeeze {a b : ℕ → ℝ}
    (h : Tendsto b atTop (𝓝 0)) (ha : ∀ᶠ n in atTop, 0 ≤ a n)
    (hab : ∀ᶠ n in atTop, a n ≤ b n) : Tendsto a atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ha hab

/-- Choose the source widths in Lemma 5.1 even when the input horizontal
scale is not an exponential sequence. The slack in the mixing assumption
also absorbs the two smaller widths. -/
theorem exists_sourceWidths_of_mixingScale {ξ : ℕ → ℝ} {β₀ γ : ℝ} {d : ℕ}
    (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (hξ : ∀ n, 0 < ξ n) (hξLim : Tendsto ξ atTop (𝓝 0))
    (hMix : SmallO (fun n => Real.exp (-(β₀ * n))) (fun n => ξ n ^ (4 * d + 2))) :
    ∃ l r : ℕ → ℝ, BoxScales γ l r ξ ∧
      SmallO (fun n => Real.exp (-(β₀ * n))) (fun n => r n ^ (4 * d) * l n ^ 2) ∧
      SmallO (fun n => r n ^ (4 * d) * l n ^ 2) (fun n => ξ n ^ (1 + γ)) := by
  let N := 4 * d + 4
  let u (n : ℕ) := max (ξ n ^ γ) (Real.exp (-(β₀ * n)) / ξ n ^ (4 * d + 2))
  let t (n : ℕ) := (u n) ^ ((2 * N : ℕ) : ℝ)⁻¹
  have hN : 0 < N := by dsimp [N]; omega
  have hNreal : 0 < ((2 * N : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hu (n : ℕ) : 0 < u n :=
    (Real.rpow_pos_of_pos (hξ n) _).trans_le (le_max_left _ _)
  have ht (n : ℕ) : 0 < t n := Real.rpow_pos_of_pos (hu n) _
  have hPow (n : ℕ) : t n ^ (2 * N) = u n := by
    rw [show t n = (u n) ^ ((2 * N : ℕ) : ℝ)⁻¹ from rfl, ← Real.rpow_mul_natCast (hu n).le,
      inv_mul_cancel₀ hNreal.ne', Real.rpow_one]
  have huLim : Tendsto u atTop (𝓝 0) := by
    have hp := hξLim.rpow_const_nhds_zero hγ
    simpa only [u, max_self] using hp.max hMix
  have htLim : Tendsto t atTop (𝓝 0) := huLim.rpow_const_nhds_zero (inv_pos.mpr hNreal)
  let r (n : ℕ) := ξ n * t n
  let l (n : ℕ) := ξ n * (t n)^2
  have hsmallProd (n : ℕ) : (r n) ^ (4 * d) * (l n) ^ 2 = ξ n ^ (4 * d + 2) * t n ^ N := by
    dsimp [r, l, N]
    rw [mul_pow, mul_pow, ← pow_mul, pow_add (ξ n), pow_add (t n)]
    ring
  refine ⟨l, r, ⟨fun n => ⟨mul_pos (hξ n) (pow_pos (ht n) _),
          mul_pos (hξ n) (ht n), hξ n⟩, hξLim, ?_, ?_, ?_⟩, ?_, ?_⟩
  · unfold SmallO
    refine tendsto_ratio_by_nonneg_squeeze htLim
      (Eventually.of_forall fun n =>
        div_nonneg (Real.rpow_nonneg (hξ n).le _) (mul_nonneg (hξ n).le (sq_nonneg _))) ?_
    filter_upwards [htLim.eventually_lt_const zero_lt_one] with n hn
    change ξ n ^ (1 + γ) / (ξ n * t n ^ 2) ≤ t n
    rw [Real.rpow_add (hξ n), Real.rpow_one, div_le_iff₀ (mul_pos (hξ n) (sq_pos_of_pos (ht n)))]
    have hx : ξ n ^ γ ≤ t n ^ 3 := calc
      _ ≤ u n := le_max_left _ _
      _ = t n ^ (2 * N) := (hPow n).symm
      _ ≤ t n ^ 3 := pow_le_pow_of_le_one (ht n).le hn.le (by dsimp [N]; omega)
    have hh := mul_le_mul_of_nonneg_left hx (hξ n).le
    exact hh.trans_eq (by ring)
  · have hEq (n : ℕ) : l n / r n = t n := by
      dsimp only [l, r]
      rw [div_eq_iff (mul_ne_zero (hξ n).ne' (ht n).ne')]
      ring
    unfold SmallO
    simpa only [hEq] using htLim
  · have hEq (n : ℕ) : r n / ξ n = t n := by
      dsimp only [r]
      rw [mul_comm, mul_div_cancel_right₀ _ (hξ n).ne']
    unfold SmallO
    simpa only [hEq] using htLim
  · unfold SmallO
    have hTN := htLim.pow N
    rw [zero_pow hN.ne'] at hTN
    refine tendsto_ratio_by_nonneg_squeeze hTN
      (Eventually.of_forall fun n =>
        div_nonneg (Real.exp_nonneg _) (mul_nonneg (pow_nonneg (mul_nonneg (hξ n).le (ht n).le) _)
          (sq_nonneg _))) (Eventually.of_forall fun n => ?_)
    change Real.exp (-(β₀ * n)) / (r n ^ (4 * d) * l n ^ 2) ≤ t n ^ N
    rw [hsmallProd, div_le_iff₀ (mul_pos (pow_pos (hξ n) _) (pow_pos (ht n) _))]
    have hx : Real.exp (-(β₀ * n)) / ξ n ^ (4 * d + 2) ≤ t n ^ (2 * N) :=
      (le_max_right (ξ n ^ γ) _).trans_eq (hPow n).symm
    have hh := (div_le_iff₀ (pow_pos (hξ n) _)).mp hx
    exact hh.trans_eq (by rw [two_mul, pow_add]; ring)
  · unfold SmallO
    have hTN := htLim.pow N
    rw [zero_pow hN.ne'] at hTN
    refine tendsto_ratio_by_nonneg_squeeze hTN
      (Eventually.of_forall fun n =>
        div_nonneg (mul_nonneg (pow_nonneg (mul_nonneg (hξ n).le (ht n).le) _) (sq_nonneg _))
          (Real.rpow_nonneg (hξ n).le _)) ?_
    filter_upwards [hξLim.eventually_lt_const zero_lt_one] with n hn
    rw [hsmallProd, div_le_iff₀ (Real.rpow_pos_of_pos (hξ n) _), mul_comm (t n ^ N)]
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg (ht n).le _)
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_ge (hξ n) hn.le
    push_cast
    nlinarith

private theorem exponentialScale_rpow (a γ : ℝ) (n : ℕ) :
    exponentialScale a n ^ γ = exponentialScale (γ * a) n := by
  simp only [exponentialScale, ← Real.exp_mul]
  congr 1
  ring

private theorem exponentialScale_natPow (a : ℝ) (p n : ℕ) :
    exponentialScale a n ^ p = exponentialScale ((p : ℝ) * a) n := by
  rw [← Real.rpow_natCast, exponentialScale_rpow]

private theorem exponentialScale_mul (a b : ℝ) (n : ℕ) :
    exponentialScale a n * exponentialScale b n = exponentialScale (a + b) n := by
  simp only [exponentialScale, ← Real.exp_add]
  congr 1
  ring

private theorem boxScales_exponential {a γ : ℝ} (ha : 0 < a) (hγ : 0 < γ) :
    BoxScales γ (exponentialScale ((1 + 2 * γ / 3) * a))
      (exponentialScale ((1 + γ / 3) * a)) (exponentialScale a) := by
  refine ⟨fun n => ⟨exponentialScale_pos _ _, exponentialScale_pos _ _,
    exponentialScale_pos _ _⟩, exponentialScale_tendsto ha, ?_, ?_, ?_⟩
  · simp_rw [exponentialScale_rpow]
    exact smallO_exponentialScale (by nlinarith [mul_pos hγ ha])
  · exact smallO_exponentialScale (by nlinarith [mul_pos hγ ha])
  · exact smallO_exponentialScale (by nlinarith [mul_pos hγ ha])

private theorem boxScales_comp {γ : ℝ} {l r ξ : ℕ → ℝ} (h : BoxScales γ l r ξ)
    {n' : ℕ → ℕ} (hFloor : Tendsto n' atTop atTop) :
    BoxScales γ (l ∘ n') (r ∘ n') (ξ ∘ n') :=
  ⟨fun n => h.1 (n' n), h.2.1.comp hFloor, h.2.2.1.comp hFloor,
    h.2.2.2.1.comp hFloor, h.2.2.2.2.comp hFloor⟩

private theorem smallO_expScale_floor {a b ε : ℝ} (ha : 0 ≤ a) (hε : 0 ≤ ε)
    (hb : a * ε < b) :
    SmallO (exponentialScale b) (fun n => exponentialScale a ⌊ε * n⌋₊) := by
  unfold SmallO
  refine tendsto_ratio_by_nonneg_squeeze (exponentialScale_tendsto (sub_pos.mpr hb))
    (Eventually.of_forall fun n => div_nonneg (exponentialScale_pos b n).le
      (exponentialScale_pos a _).le)
    (Eventually.of_forall fun n => ?_)
  simp only [exponentialScale, ← Real.exp_sub, Real.exp_le_exp]
  have h := Nat.floor_le (mul_nonneg hε (Nat.cast_nonneg n))
  nlinarith [mul_le_mul_of_nonneg_left h ha]

/-- If the source cap rate exceeds the middle rate times `1+γ`, the
remaining rates in both passages are compatible for small precision. -/
theorem exists_lemma52_exponential_rate_gaps {a c γ : ℝ} (hc : 0 < c)
    (hInter : (1 + γ) * c < a) (hγ₁ : γ ≤ 1) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀,
      ε ≤ 1 / 4 ∧
      2 * Real.sqrt (deltaOf ε) < c ∧
      (1 + γ) * c < a - 2 * Real.sqrt (deltaOf ε) ∧
      deltaOf ε + 2 * Real.sqrt (deltaOf ε) < ε * c ∧
      (1 + γ) * (ε * c / 4) + 2 * Real.sqrt (deltaOf ε) < ε * c ∧
      deltaOf ε < ε * c / 4 := by
  let ε₀ := min (min (1 / 4) (c / 1024)) ((a - (1 + γ) * c) / 8)
  have hε₀ : 0 < ε₀ := lt_min (lt_min (by norm_num) (by positivity))
    (div_pos (sub_pos.mpr hInter) (by norm_num))
  refine ⟨ε₀, hε₀, fun ε hε => ?_⟩
  have hε₀ : 0 < ε := hε.1
  have hεSmall : ε ≤ 1 / 4 := hε.2.le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hε₁ : ε ≤ 1 := hεSmall.trans (by norm_num)
  have hεc : ε < c / 1024 := hε.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hεGap : ε < (a - (1 + γ) * c) / 8 := hε.2.trans_le (min_le_right _ _)
  have hN : 4 ≤ bigN := by unfold bigN; norm_num
  have hd : 0 ≤ deltaOf ε := by unfold deltaOf; positivity
  have hd4 : deltaOf ε ≤ ε ^ 4 := by
    rw [deltaOf]
    exact pow_le_pow_of_le_one hε₀.le hε₁ hN
  have hd2 : deltaOf ε ≤ ε ^ 2 :=
    hd4.trans (pow_le_pow_of_le_one hε₀.le hε₁ (by decide : 2 ≤ 4))
  have hs : Real.sqrt (deltaOf ε) ≤ ε ^ 2 := by
    have hSq : ε ^ 4 = (ε ^ 2) ^ 2 := by ring
    rw [hSq] at hd4
    exact (Real.sqrt_le_sqrt hd4).trans_eq (Real.sqrt_sq (sq_nonneg ε))
  have hs' : Real.sqrt (deltaOf ε) ≤ ε :=
    hs.trans (by nlinarith only [mul_nonneg hε₀.le (sub_nonneg.mpr hε₁)])
  have hεSqGap : ε ^ 2 < ε * c / 1024 := by
    have h := mul_lt_mul_of_pos_left hεc hε₀
    nlinarith only [h]
  have hγεc := mul_le_mul_of_nonneg_right hγ₁ (mul_nonneg hε₀.le hc.le)
  have hds := Real.sqrt_nonneg (deltaOf ε)
  generalize deltaOf ε = δ at hd hd2 hs hs' hds ⊢
  refine ⟨hεSmall, ?_, ?_, ?_, ?_, ?_⟩ <;>
    nlinarith only [hd, hd2, hs, hs', hds, hεc, hεGap, hεSqGap, hγεc, hε₀, hc, hInter]

private theorem fakeCSScales_exponential_floor {β₀ γ δ ε a c : ℝ} {d : ℕ}
    (hγ : 0 < γ) (hδ : 0 < δ) (hε : 0 < ε)
    (ha : 0 < a) (hc : 0 < c)
    (hMix : ((4 * (d : ℝ)) * ((1 + γ / 3) * a) + 2 * ((1 + 2 * γ / 3) * a)) * ε < β₀)
    (hBridge : (1 + γ) * c + 2 * Real.sqrt δ < a * ε)
    (hEnd : δ < c) :
    FakeCSScales β₀ γ δ d
      (fun n => exponentialScale ((1 + 2 * γ / 3) * a) ⌊ε * n⌋₊)
      (fun n => exponentialScale ((1 + γ / 3) * a) ⌊ε * n⌋₊)
      (fun n => exponentialScale a ⌊ε * n⌋₊)
      (exponentialScale ((1 + 2 * γ / 3) * c))
      (exponentialScale ((1 + γ / 3) * c)) (exponentialScale c) := by
  have hFloor : Tendsto (fun n : ℕ => ⌊ε * n⌋₊) atTop atTop :=
    tendsto_nat_floor_mul_atTop ε hε
  let A := (4 * (d : ℝ)) * ((1 + γ / 3) * a) + 2 * ((1 + 2 * γ / 3) * a)
  have hA : 0 < A := by dsimp [A]; positivity
  have hProd (n : ℕ) :
      exponentialScale ((1 + γ / 3) * a) ⌊ε * n⌋₊ ^ (4 * d) *
        exponentialScale ((1 + 2 * γ / 3) * a) ⌊ε * n⌋₊ ^ 2 =
      exponentialScale A ⌊ε * n⌋₊ := by
    rw [exponentialScale_natPow, exponentialScale_natPow, exponentialScale_mul]
    congr 1
    push_cast
    rfl
  have hProdGap : (1 + γ) * a < A := by
    have hAdd : 0 ≤ (4 * (d : ℝ)) * ((1 + γ / 3) * a) := by positivity
    dsimp [A]
    nlinarith [mul_pos ha hγ]
  refine ⟨boxScales_comp (boxScales_exponential ha hγ) hFloor, boxScales_exponential hc hγ,
    ?_, ?_, ?_, ?_, smallO_exponentialScale hEnd⟩
  · simp_rw [hProd]
    exact smallO_expScale_floor hA.le hε.le hMix
  · simp_rw [hProd, exponentialScale_rpow]
    exact (smallO_exponentialScale hProdGap).comp hFloor
  · have hEq (n : ℕ) :
        exponentialScale a ⌊ε * n⌋₊ /
          (Real.exp (2 * Real.sqrt δ * n) * exponentialScale a ⌊ε * n⌋₊) =
        exponentialScale (2 * Real.sqrt δ) n := by
      rw [div_eq_iff (mul_ne_zero (Real.exp_ne_zero _) (exponentialScale_pos a _).ne')]
      change _ = Real.exp (-(2 * Real.sqrt δ * n)) * (Real.exp (2 * Real.sqrt δ * n) * _)
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    unfold SmallO
    simpa only [hEq] using
      exponentialScale_tendsto (show 0 < 2 * Real.sqrt δ by positivity)
  · have hRatio (n : ℕ) :
        Real.exp (2 * Real.sqrt δ * n) * exponentialScale a ⌊ε * n⌋₊ /
          exponentialScale c n ^ (1 + γ) =
        exponentialScale a ⌊ε * n⌋₊ / exponentialScale ((1 + γ) * c + 2 * Real.sqrt δ) n := by
      rw [exponentialScale_rpow, ← exponentialScale_mul]
      have hv : Real.exp (2 * Real.sqrt δ * n) = (exponentialScale (2 * Real.sqrt δ) n)⁻¹ := by
        rw [exponentialScale, Real.exp_neg, inv_inv]
      rw [hv]
      simp only [div_eq_mul_inv, mul_inv]
      ring
    unfold SmallO
    simp_rw [hRatio]
    exact tendsto_exp_floor_ratio ha.le hBridge

/-- Scale choices for the source, intermediate and final boxes. These are
purely numerical data and make no claim about the existence of the boxes. -/
structure Lemma52ScaleData (β₀ γ ε : ℝ) (d : ℕ) (ξ : ℕ → ℝ) where
  initialRadius : ℕ → ℝ
  initialBoundary : ℕ → ℝ
  initialWidth : ℕ → ℝ
  middleRadius : ℕ → ℝ
  middleBoundary : ℕ → ℝ
  middleWidth : ℕ → ℝ
  finalRadius : ℕ → ℝ
  finalBoundary : ℕ → ℝ
  finalWidth : ℕ → ℝ
  initial_le : ∀ n, initialRadius n ≤ ξ n
  middleRate : ℝ
  middleRate_pos : 0 < middleRate
  middleRadius_eq : ∀ n, middleRadius n = Real.exp (-(middleRate * n))
  finalRadius_eq : ∀ n, finalRadius n = Real.exp (-(ε * middleRate / 4 * n))
  first : FakeCSScales β₀ γ (deltaOf ε) d initialBoundary initialWidth initialRadius
    middleBoundary middleWidth middleRadius
  firstMix : SmallO (fun n => Real.exp (-(β₀ * n))) (fun n => initialRadius n ^ (4 * d + 2))
  firstGap : SmallO (fun n => initialRadius n ^ (4 * d + 2))
    (fun n => Real.exp (2 * Real.sqrt (deltaOf ε) * n) * initialRadius n)
  middleGap : SmallO middleRadius (fun n => Real.exp (-(2 * Real.sqrt (deltaOf ε) * n)))
  second : FakeCSScales β₀ γ (deltaOf ε) d
    (fun n => middleBoundary ⌊ε * n⌋₊)
    (fun n => middleWidth ⌊ε * n⌋₊)
    (fun n => middleRadius ⌊ε * n⌋₊)
    finalBoundary finalWidth finalRadius
  effectiveWidth : ∀ A : ℝ, 0 ≤ A → ∀ᶠ n : ℕ in atTop,
    A * middleWidth ⌊ε * n⌋₊ * Real.exp (2 * Real.sqrt (deltaOf ε) * n) ≤
      Real.exp (-(deltaOf ε * n))

/-- Construct the three families of widths from their rate gaps. -/
theorem lemma52_scaleData_of_rate_gaps {β₀ γ a c ε : ℝ} {d : ℕ}
    (ha : 0 < a) (hc : 0 < c) (hInter : (1 + γ) * c < a)
    (hGap : a < β₀ / (4 * (d : ℝ) + 2)) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hεPos : 0 < ε) (hεSmall : ε ≤ 1 / 4)
    (hMiddleGap : 2 * Real.sqrt (deltaOf ε) < c)
    (hFirstBridge : (1 + γ) * c < a - 2 * Real.sqrt (deltaOf ε))
    (hEffective : deltaOf ε + 2 * Real.sqrt (deltaOf ε) < ε * c)
    (hSecondBridge : (1 + γ) * (ε * c / 4) + 2 * Real.sqrt (deltaOf ε) < ε * c)
    (hEnd : deltaOf ε < ε * c / 4)
    (ξ : ℕ → ℝ) (hξ : ∀ n, 0 < ξ n)
    (hMix : SmallO (fun n => Real.exp (-(β₀ / (4 * (d : ℝ) + 2) * n))) ξ) :
    ∃ H : Lemma52ScaleData β₀ γ ε d ξ,
      (∀ n, H.initialRadius n = min (ξ n) (Real.exp (-(a * n)))) ∧
      H.middleRate = c := by
  have hε₁ : ε ≤ 1 := hεSmall.trans (by norm_num)
  have hδ : 0 < deltaOf ε := by unfold deltaOf; positivity
  have hS : 0 < 2 * Real.sqrt (deltaOf ε) := by positivity
  let a₂ := c
  let a₃ := ε * a₂ / 4
  let ξ₁ (n : ℕ) := min (ξ n) (exponentialScale a n)
  let ξ₂ := exponentialScale a₂
  let l₂ := exponentialScale ((1 + 2 * γ / 3) * a₂)
  let r₂ := exponentialScale ((1 + γ / 3) * a₂)
  let ξ₃ := exponentialScale a₃
  let l₃ := exponentialScale ((1 + 2 * γ / 3) * a₃)
  let r₃ := exponentialScale ((1 + γ / 3) * a₃)
  have ha₂ : 0 < a₂ := hc
  have ha₃ : 0 < a₃ := by dsimp [a₃]; positivity
  have hξ₁ (n : ℕ) : 0 < ξ₁ n := lt_min (hξ n) (exponentialScale_pos a n)
  have hξ₁Lim : Tendsto ξ₁ atTop (𝓝 0) :=
    tendsto_ratio_by_nonneg_squeeze (exponentialScale_tendsto ha)
      (Eventually.of_forall fun n => (hξ₁ n).le) (Eventually.of_forall fun _ => min_le_right _ _)
  have hp : 4 * d + 2 ≠ 0 := by omega
  have hFirstMix : SmallO (fun n => Real.exp (-(β₀ * n))) (fun n => ξ₁ n ^ (4 * d + 2)) := by
    have hSmall := smallO_exp_scale_pow (p := 4 * d + 2) hp (smallO_min_exp_scale hξ hGap hMix)
    have hrate : ((4 * d + 2 : ℕ) : ℝ) * (β₀ / (4 * (d : ℝ) + 2)) = β₀ := by
      push_cast
      field_simp [show 4 * (d : ℝ) + 2 ≠ 0 by positivity]
    simpa only [hrate, ξ₁, exponentialScale] using hSmall
  obtain ⟨l₁, r₁, hBox₁, hMix₁, hLower₁⟩ := exists_sourceWidths_of_mixingScale
    hγ hγ₁ hξ₁ hξ₁Lim hFirstMix
  have hSourceGap : SmallO ξ₁ (fun n => Real.exp (2 * Real.sqrt (deltaOf ε) * n) * ξ₁ n) := by
    have he (n : ℕ) : ξ₁ n / (Real.exp (2 * Real.sqrt (deltaOf ε) * n) * ξ₁ n) =
        exponentialScale (2 * Real.sqrt (deltaOf ε)) n := by
      rw [div_eq_iff (mul_ne_zero (Real.exp_ne_zero _) (hξ₁ n).ne')]
      change _ = Real.exp (-(2 * Real.sqrt (deltaOf ε) * n)) * (Real.exp (2 * Real.sqrt (deltaOf ε) * n) * _)
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    unfold SmallO
    simpa only [he] using exponentialScale_tendsto hS
  have hFirstAux : SmallO (fun n => ξ₁ n ^ (4 * d + 2))
      (fun n => Real.exp (2 * Real.sqrt (deltaOf ε) * n) * ξ₁ n) := by
    unfold SmallO
    refine tendsto_ratio_by_nonneg_squeeze hSourceGap
      (Eventually.of_forall fun n => div_nonneg (pow_nonneg (hξ₁ n).le _)
        (mul_nonneg (Real.exp_nonneg _) (hξ₁ n).le)) ?_
    filter_upwards [hξ₁Lim.eventually_lt_const zero_lt_one] with n hn
    have hPow : ξ₁ n ^ (4 * d + 2) ≤ ξ₁ n := by
      simpa only [pow_one] using pow_le_pow_of_le_one (hξ₁ n).le hn.le
        (show 1 ≤ 4 * d + 2 by omega)
    exact div_le_div_of_nonneg_right hPow (mul_nonneg (Real.exp_nonneg _) (hξ₁ n).le)
  have hBridge₁ : SmallO (fun n => Real.exp (2 * Real.sqrt (deltaOf ε) * n) * ξ₁ n)
      (fun n => ξ₂ n ^ (1 + γ)) := by
    unfold SmallO
    have hx : 0 < a - 2 * Real.sqrt (deltaOf ε) - (1 + γ) * a₂ := by
      exact sub_pos.mpr hFirstBridge
    refine tendsto_ratio_by_nonneg_squeeze (exponentialScale_tendsto hx)
      (Eventually.of_forall fun n => div_nonneg (mul_nonneg (Real.exp_nonneg _) (hξ₁ n).le)
        (Real.rpow_nonneg (exponentialScale_pos a₂ n).le _)) ?_
    refine Eventually.of_forall fun n => ?_
    calc
      _ ≤ Real.exp (2 * Real.sqrt (deltaOf ε) * n) * exponentialScale a n / ξ₂ n ^ (1 + γ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_right _ _) (Real.exp_nonneg _))
          (Real.rpow_nonneg (exponentialScale_pos a₂ n).le _)
      _ = _ := by
        change _ / exponentialScale a₂ n ^ (1 + γ) = _
        rw [exponentialScale_rpow]
        simp only [exponentialScale, ← Real.exp_add, ← Real.exp_sub]
        apply congrArg Real.exp
        generalize Real.sqrt (deltaOf ε) = s
        ring
  have hδMiddle : deltaOf ε < a₂ := by
    have hδ' : deltaOf ε < ε * a₂ :=
      (le_add_of_nonneg_right (a := deltaOf ε) hS.le).trans_lt hEffective
    exact hδ'.trans_le (mul_le_of_le_one_left ha₂.le hε₁)
  have hSecondMix :
      ((4 * (d : ℝ)) * ((1 + γ / 3) * a₂) + 2 * ((1 + 2 * γ / 3) * a₂)) * ε < β₀ := by
    have hB : (4 * (d : ℝ)) * ((1 + γ / 3) * a₂) + 2 * ((1 + 2 * γ / 3) * a₂)
        ≤ (4 * (d : ℝ) + 2) * (2 * a₂) := by
      rw [add_mul (4 * (d : ℝ)) 2 (2 * a₂)]
      refine add_le_add (mul_le_mul_of_nonneg_left ?_ (show 0 ≤ 4 * (d : ℝ) by positivity))
        (mul_le_mul_of_nonneg_left ?_ (show 0 ≤ (2 : ℝ) by norm_num)) <;>
        nlinarith [mul_le_mul_of_nonneg_right hγ₁ ha₂.le]
    have hC : a₂ < a :=
      (le_mul_of_one_le_left ha₂.le (by linarith)).trans_lt hInter
    have hεa : (2 * a₂) * ε ≤ a₂ := by
      nlinarith [mul_le_mul_of_nonneg_left hεSmall ha₂.le]
    have hD : (4 * (d : ℝ) + 2) * a < β₀ := by
      rw [mul_comm]
      exact (lt_div_iff₀ (by positivity)).mp hGap
    calc
      _ ≤ ((4 * (d : ℝ) + 2) * (2 * a₂)) * ε := mul_le_mul_of_nonneg_right hB hεPos.le
      _ = (4 * (d : ℝ) + 2) * ((2 * a₂) * ε) := mul_assoc _ _ _
      _ ≤ (4 * (d : ℝ) + 2) * a₂ := mul_le_mul_of_nonneg_left hεa (by positivity)
      _ < (4 * (d : ℝ) + 2) * a := mul_lt_mul_of_pos_left hC (by positivity)
      _ < β₀ := hD
  refine ⟨{
    initialRadius := ξ₁
    initialBoundary := l₁
    initialWidth := r₁
    middleRadius := ξ₂
    middleBoundary := l₂
    middleWidth := r₂
    finalRadius := ξ₃
    finalBoundary := l₃
    finalWidth := r₃
    initial_le := fun _ => min_le_left _ _
    middleRate := a₂
    middleRate_pos := ha₂
    middleRadius_eq := fun _ => rfl
    finalRadius_eq := fun _ => rfl
    first := ⟨hBox₁, boxScales_exponential ha₂ hγ, hMix₁, hLower₁,
      hSourceGap, hBridge₁, smallO_exponentialScale hδMiddle⟩
    firstMix := hFirstMix
    firstGap := hFirstAux
    middleGap := smallO_exponentialScale hMiddleGap
    second := fakeCSScales_exponential_floor hγ hδ hεPos ha₂ ha₃ hSecondMix
      (by rw [mul_comm a₂ ε]; exact hSecondBridge) hEnd
    effectiveWidth := ?_ }, fun _ => rfl, rfl⟩
  intro A hA
  have hEffective' : deltaOf ε + 2 * Real.sqrt (deltaOf ε) < a₂ * ε := by
    rw [mul_comm a₂ ε]
    exact hEffective
  filter_upwards [eventually_effective_leaf_width A ha₂.le hEffective'] with n hn
  refine le_trans ?_ hn
  apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
  apply mul_le_mul_of_nonneg_left _ hA
  apply Real.exp_le_exp.mpr
  apply neg_le_neg
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  exact le_mul_of_one_le_left ha₂.le (by linarith)

/-- The upper bound on the width exponent may be chosen before the precision.
This permits the chart estimates to choose a smaller width exponent later. -/
theorem exists_lemma52_scaleData_uniform {β₀ a c Γ : ℝ} {d : ℕ}
    (ha : 0 < a) (hc : 0 < c) (hInter : (1 + Γ) * c < a)
    (hGap : a < β₀ / (4 * (d : ℝ) + 2)) (hΓ₁ : Γ ≤ 1) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀, ∀ γ ∈ Ioc 0 Γ, ∀ ξ : ℕ → ℝ, (∀ n, 0 < ξ n) →
      SmallO (fun n => Real.exp (-(β₀ / (4 * (d : ℝ) + 2) * n))) ξ →
      ∃ H : Lemma52ScaleData β₀ γ ε d ξ,
        (∀ n, H.initialRadius n = min (ξ n) (Real.exp (-(a * n)))) ∧
        H.middleRate = c := by
  obtain ⟨ε₀, hε₀, hGaps⟩ := exists_lemma52_exponential_rate_gaps hc hInter hΓ₁
  refine ⟨ε₀, hε₀, fun ε hε γ hγ ξ hξ hMix => ?_⟩
  obtain ⟨hεSmall, hMiddleGap, hFirstBridge, hEffective, hSecondBridge, hEnd⟩ := hGaps ε hε
  have hLe : (1 + γ) * c ≤ (1 + Γ) * c :=
    mul_le_mul_of_nonneg_right (add_le_add_right hγ.2 1) hc.le
  have hLe' : (1 + γ) * (ε * c / 4) ≤ (1 + Γ) * (ε * c / 4) :=
    mul_le_mul_of_nonneg_right (add_le_add_right hγ.2 1) (by positivity [hε.1])
  exact lemma52_scaleData_of_rate_gaps ha hc (hLe.trans_lt hInter) hGap hγ.1 (hγ.2.trans hΓ₁)
    hε.1 hεSmall hMiddleGap (hLe.trans_lt hFirstBridge) hEffective
    ((add_le_add hLe' le_rfl).trans_lt hSecondBridge) hEnd ξ hξ hMix

/-- Both applications have compatible scales for sufficiently small precision. -/
theorem exists_lemma52_scaleData {β₀ γ a c : ℝ} {d : ℕ}
    (ha : 0 < a) (hc : 0 < c) (hInter : (1 + γ) * c < a)
    (hGap : a < β₀ / (4 * (d : ℝ) + 2)) (hγ : 0 < γ) (hγ₁ : γ ≤ 1) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀, ∀ ξ : ℕ → ℝ, (∀ n, 0 < ξ n) →
      SmallO (fun n => Real.exp (-(β₀ / (4 * (d : ℝ) + 2) * n))) ξ →
      ∃ H : Lemma52ScaleData β₀ γ ε d ξ,
        (∀ n, H.initialRadius n = min (ξ n) (Real.exp (-(a * n)))) ∧
        H.middleRate = c := by
  obtain ⟨ε₀, hε₀, h⟩ := exists_lemma52_scaleData_uniform ha hc hInter hGap hγ₁
  exact ⟨ε₀, hε₀, fun ε hε => h ε hε γ ⟨hγ, le_rfl⟩⟩

/-- The middle-scale rate can be arbitrarily close to the mixing threshold
from below. The allowed exponent `γ` for the widths depends on the gap. -/
theorem exists_lemma52_boundary_rate_choices {b κ : ℝ} (hb : 0 < b) (hκ : 0 < κ) :
    ∃ a c γ : ℝ, 0 < a ∧ 0 < c ∧ 0 < γ ∧ γ ≤ 1 ∧
      (1 + γ) * c < a ∧ a < b ∧ (1 + γ) * b < κ + c := by
  let t := min (b / 8) (κ / 8)
  have ht : 0 < t := lt_min (by positivity) (by positivity)
  have htb : t ≤ b / 8 := min_le_left _ _
  have htκ : t ≤ κ / 8 := min_le_right _ _
  let a := b - t
  let c := b - 2 * t
  let γ := t / (4 * b)
  have hc : 0 < c := by dsimp [c]; linarith
  have hcb : c ≤ b := by dsimp [c]; linarith
  have hγ : 0 < γ := div_pos ht (by positivity)
  have hγ₁ : γ ≤ 1 := (div_le_iff₀ (by positivity : 0 < 4 * b)).mpr (by linarith)
  have hγb : γ * (4 * b) = t := div_mul_cancel₀ _ (by positivity)
  have hγc : γ * c ≤ t / 4 := by
    have h := mul_le_mul_of_nonneg_left hcb hγ.le
    linarith
  refine ⟨a, c, γ, ?_, hc, hγ, hγ₁, ?_, ?_, ?_⟩ <;> dsimp [a, c] at * <;> nlinarith

/-- A pulled-back middle box has a negligible width relative to the capped
source scale, if its inverse contraction supplies the remaining rate gap. -/
theorem smallO_lemma52_pulledBack_width {b a c κ : ℝ} (hab : a < b) (hRate : b ≤ κ + c)
    {ξ : ℕ → ℝ} (hξ : ∀ n, 0 < ξ n)
    (hMix : SmallO (fun n => Real.exp (-(b * n))) ξ) :
    SmallO (fun n => Real.exp (-(κ * n)) * Real.exp (-(c * n)))
      (fun n => min (ξ n) (Real.exp (-(a * n)))) := by
  have hCap := smallO_min_exp_scale hξ hab hMix
  unfold SmallO
  refine tendsto_ratio_by_nonneg_squeeze hCap (Eventually.of_forall fun n => ?_)
    (Eventually.of_forall fun n => ?_)
  · exact div_nonneg (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))
      (le_min (hξ n).le (Real.exp_nonneg _))
  · apply div_le_div_of_nonneg_right _ (le_min (hξ n).le (Real.exp_nonneg _))
    change Real.exp (-(κ * n)) * Real.exp (-(c * n)) ≤ Real.exp (-(b * n))
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right hRate (Nat.cast_nonneg n)])

private theorem smallO_trans_positive {u v w : ℕ → ℝ} (hv : ∀ n, 0 < v n) (hw : ∀ n, 0 < w n)
    (huv : SmallO u v) (hvw : SmallO v w) : SmallO u w := by
  unfold SmallO at *
  have h := huv.mul hvw
  rw [zero_mul] at h
  convert h using 1
  funext n
  field_simp [(hv n).ne', (hw n).ne']

/-- The first pullback is narrower than the source P4 margin, even for an
arbitrary input sequence at the mixing threshold. -/
theorem smallO_lemma52_first_pulledBack_boundary
    {b a c κ γ : ℝ} (hab : a < b) (hγ : 0 ≤ γ) (hRate : (1 + γ) * b ≤ κ + c)
    {ξ l : ℕ → ℝ} (hξ : ∀ n, 0 < ξ n) (hl : ∀ n, 0 < l n)
    (hMix : SmallO (fun n => Real.exp (-(b * n))) ξ)
    (hWidth : SmallO (fun n => (min (ξ n) (Real.exp (-(a * n)))) ^ (1 + γ)) l) :
    SmallO (fun n => Real.exp (-(κ * n)) * Real.exp (-(c * n))) l := by
  let source (n : ℕ) := min (ξ n) (exponentialScale a n)
  have hPos (n : ℕ) : 0 < source n := lt_min (hξ n) (exponentialScale_pos a n)
  have hCap : Tendsto (fun n => exponentialScale b n / source n) atTop (𝓝 0) :=
    smallO_min_exp_scale hξ hab hMix
  have hExp (n : ℕ) : (exponentialScale b n / source n) ^ (1 + γ) =
      exponentialScale ((1 + γ) * b) n / source n ^ (1 + γ) := by
    rw [Real.div_rpow (exponentialScale_pos b n).le (hPos n).le, exponentialScale_rpow]
  have hCapPow : Tendsto (fun n => exponentialScale ((1 + γ) * b) n / source n ^ (1 + γ)) atTop (𝓝 0) := by
    simpa only [hExp] using hCap.rpow_const_nhds_zero (show 0 < 1 + γ by positivity)
  have hPu : SmallO (fun n => Real.exp (-(κ * n)) * Real.exp (-(c * n)))
      (fun n => source n ^ (1 + γ)) := by
    unfold SmallO
    refine tendsto_ratio_by_nonneg_squeeze hCapPow (Eventually.of_forall fun n => ?_)
      (Eventually.of_forall fun n => ?_)
    · exact div_nonneg (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))
        (Real.rpow_nonneg (hPos n).le _)
    · apply div_le_div_of_nonneg_right _ (Real.rpow_nonneg (hPos n).le _)
      change Real.exp (-(κ * n)) * Real.exp (-(c * n)) ≤ Real.exp (-((1 + γ) * b * n))
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right hRate (Nat.cast_nonneg n)])
  exact smallO_trans_positive (fun n => Real.rpow_pos_of_pos (hPos n) _) hl hPu hWidth

/-- The same margin for the second pullback, using the middle box evaluated
at `⌊εn⌋` and the final box evaluated at `n`. -/
theorem smallO_lemma52_second_pulledBack_boundary
    {c ε κ γ : ℝ} (hc : 0 ≤ c) (hε : 0 ≤ ε) (hγ : 0 ≤ γ)
    (hRate : ((1 + γ) * c) * ε < κ + ε * c / 4)
    {l : ℕ → ℝ} (hl : ∀ n, 0 < l n)
    (hWidth : SmallO (fun n => Real.exp (-(c * ⌊ε * n⌋₊)) ^ (1 + γ)) l) :
    SmallO (fun n => Real.exp (-(κ * n)) * Real.exp (-(ε * c / 4 * n))) l := by
  have hPull : SmallO (fun n => exponentialScale κ n * exponentialScale (ε * c / 4) n)
      (fun n => exponentialScale c ⌊ε * n⌋₊ ^ (1 + γ)) := by
    simp_rw [exponentialScale_mul, exponentialScale_rpow]
    exact smallO_expScale_floor (by positivity) hε hRate
  exact smallO_trans_positive (fun n => Real.rpow_pos_of_pos (exponentialScale_pos c _) _) hl hPull hWidth

/-- The pullback fits in the core of the source box once the radius and
inverse scale comparisons hold. -/
theorem eventually_lemma52_full_crossing_scales {γ τ lam δ Λ : ℝ} (hτ : 0 < τ) (hlam : 0 < lam)
    {l r ξ lb rb ξb : ℕ → ℝ} (hS : BoxScales γ l r ξ) (hSb : BoxScales γ lb rb ξb)
    (hInv : SmallO (fun n => Real.exp (-(lam / 2 * n)) * ξb n) l) :
    ∀ᶠ n in atTop,
      r n ≤ ξ n ∧ rb n ≤ ξb n ∧
      Λ * ξ n ≤ Real.exp (-δ) * τ ∧ Λ * ξb n ≤ Real.exp (-δ) * τ ∧
      l n ≤ τ / 4 ∧ (2 * τ⁻¹ ^ 2 + 1) * ξ n ≤ 3 / 4 * τ ∧
      (2 * τ⁻¹ ^ 3) * (Real.exp (-(lam / 2 * n)) * ξb n) < τ * l n ∧
      (2 * τ⁻¹ ^ 3) * (ξ n + Real.exp (-(lam / 2 * n)) * ξb n) < τ ^ 2 / 4 := by
  let K := 2 * τ⁻¹ ^ 3
  have hExp : Tendsto (fun n : ℕ => Real.exp (-(lam / 2 * n))) atTop (𝓝 0) :=
    exponentialScale_tendsto (half_pos hlam)
  have hInv₀ : Tendsto (fun n : ℕ => Real.exp (-(lam / 2 * n)) * ξb n) atTop (𝓝 0) := by
    simpa only [zero_mul] using hExp.mul hSb.2.1
  have hSize : Tendsto (fun n => K * (ξ n + Real.exp (-(lam / 2 * n)) * ξb n)) atTop (𝓝 0) := by
    simpa only [add_zero, mul_zero] using (hS.2.1.add hInv₀).const_mul K
  have hL : Tendsto l atTop (𝓝 0) := by
    refine tendsto_ratio_by_nonneg_squeeze hS.2.1
      (Eventually.of_forall fun n => (hS.1 n).1.le) ?_
    filter_upwards [hS.2.2.2.1.eventually_lt_const one_pos, hS.2.2.2.2.eventually_lt_const one_pos]
      with n h₁ h₂
    exact ((div_lt_one (hS.1 n).2.1).mp h₁).le.trans ((div_lt_one (hS.1 n).2.2).mp h₂).le
  have hShift : Tendsto (fun n : ℕ => K * (Real.exp (-(lam / 2 * n)) * ξb n / l n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hInv.const_mul K
  have hRad : Tendsto (fun n => Λ * ξ n) atTop (𝓝 0) := by simpa only [mul_zero] using hS.2.1.const_mul Λ
  have hRadb : Tendsto (fun n => Λ * ξb n) atTop (𝓝 0) := by simpa only [mul_zero] using hSb.2.1.const_mul Λ
  have hNorm : Tendsto (fun n => (2 * τ⁻¹ ^ 2 + 1) * ξ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using hS.2.1.const_mul (2 * τ⁻¹ ^ 2 + 1)
  filter_upwards [hS.2.2.2.2.eventually_lt_const one_pos, hSb.2.2.2.2.eventually_lt_const one_pos,
    hRad.eventually_lt_const (show 0 < Real.exp (-δ) * τ by positivity),
    hRadb.eventually_lt_const (show 0 < Real.exp (-δ) * τ by positivity),
    hL.eventually_lt_const (show 0 < τ / 4 by positivity),
    hNorm.eventually_lt_const (show 0 < 3 / 4 * τ by positivity),
    hShift.eventually_lt_const hτ, hSize.eventually_lt_const (show 0 < τ ^ 2 / 4 by positivity)]
    with n hr hrb hR hRb hL' hN hShift' hSize'
  refine ⟨((div_lt_one (hS.1 n).2.2).mp hr).le, ((div_lt_one (hSb.1 n).2.2).mp hrb).le,
    hR.le, hRb.le, hL'.le, hN.le, ?_, hSize'⟩
  rw [← mul_div_assoc] at hShift'
  exact (div_lt_iff₀ (hS.1 n).1).mp hShift'

/-- For a fixed number of loss estimates, an internal precision can be
chosen so their additive and multiplicative errors fit the selection budget. -/
theorem exists_lemma52_internal_precision {ε : ℝ} (hε : 0 < ε) (N : ℕ) :
    ∃ θ₀ > 0, ∀ θ ∈ Ioo 0 θ₀,
      θ < ε ∧ (N : ℝ) * θ < ε ^ 2 / 16 ∧ (1 + θ) ^ N < 1 + ε ^ 2 / 16 := by
  have hBudget : 0 < ε ^ 2 / 16 := by positivity
  have hSum : ContinuousAt (fun θ : ℝ => (N : ℝ) * θ) 0 := by fun_prop
  have hProd : ContinuousAt (fun θ : ℝ => (1 + θ) ^ N) 0 := by fun_prop
  have hSmallSum : ∀ᶠ θ : ℝ in 𝓝 0, (N : ℝ) * θ < ε ^ 2 / 16 :=
    hSum.eventually_lt_const (by simpa only [mul_zero] using hBudget)
  have hSmallProd : ∀ᶠ θ : ℝ in 𝓝 0, (1 + θ) ^ N < 1 + ε ^ 2 / 16 :=
    hProd.eventually_lt_const (by simpa using lt_add_of_pos_right (1 : ℝ) hBudget)
  have hSmall : ∀ᶠ θ : ℝ in 𝓝 0, θ < ε := Iio_mem_nhds hε
  obtain ⟨t, ht, hBall⟩ := Metric.mem_nhds_iff.mp
    (hSmall.and (hSmallSum.and hSmallProd))
  refine ⟨t, ht, fun θ hθ => hBall ?_⟩
  rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_pos hθ.1]
  exact hθ.2

end RenormalisationCLT.Pesin.Maldonado
