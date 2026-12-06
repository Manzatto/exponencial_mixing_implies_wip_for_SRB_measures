import RenormalisationCLT.Pesin.Charts.Radius
import RenormalisationCLT.Pesin.Unstable.GlobalChartExtension

/-! Simultaneous smooth global extensions at tempered chart radii. -/

open Set Filter Metric MeasureTheory
open scoped ContDiff NNReal Topology

noncomputable section

namespace RenormalisationCLT.PesinCharts

open PesinCore

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {R : Set X}

/-- A tempered comparison for a family of local maps can be absorbed into their
cutoff radii. Both nonlinear deviations and the derivative Hölder constant
of the resulting global maps can be made uniformly small. -/
theorem exists_tempered_smooth_extensions (T : X ≃ᵐ X) {K : X → ℝ}
    (hKm : Measurable K) (hKone : ∀ x, 1 ≤ K x)
    {σ β s B δ : ℝ} (hσF : ∀ x, K (T x) ≤ Real.exp σ * K x)
    (hσB : ∀ x, K (T.symm x) ≤ Real.exp σ * K x)
    (hβ : 0 < β) (hβ' : β ≤ 1) (hs : 0 < s) (hB : 0 ≤ B) (hδ : 0 < δ)
    (A : R → E ≃L[ℝ] E) (f : R → E → E) (G : ℝ≥0)
    (hG : ∀ x, ‖((A x).symm : E →L[ℝ] E)‖₊ ≤ G)
    (h₀ : ∀ x, f x 0 = 0)
    (hLin : ∀ x, HasFDerivAt (f x) (A x : E →L[ℝ] E) 0)
    (hC : ∀ x, ∀ v ∈ closedBall (0 : E) s, ContDiffAt ℝ 1 (f x) v)
    (hHolder : ∀ x, ∀ p ∈ closedBall (0 : E) s, ∀ q ∈ closedBall (0 : E) s,
      ‖fderiv ℝ (f x) p - fderiv ℝ (f x) q‖ ≤ (B * K x) * ‖p - q‖ ^ β) :
    ∃ ρ : X → ℝ, Measurable ρ ∧ (∀ x, 0 < ρ x ∧ ρ x ≤ min 1 (s / 2) ∧ K x * ρ x ≤ 1) ∧
      (∀ x, Real.exp (-(σ / (β / 2))) * ρ x ≤ ρ (T x) ∧
        ρ (T x) ≤ Real.exp (σ / (β / 2)) * ρ x) ∧
      ∃ F : R → E ≃ₜ E, ∀ x : R,
        (∀ v ∈ closedBall (0 : E) (ρ x), F x v = f x v) ∧
        ContDiff ℝ 1 (F x : E → E) ∧ ContDiff ℝ 1 ((F x).symm : E → E) ∧ F x 0 = 0 ∧
        fderiv ℝ (F x) 0 = (A x : E →L[ℝ] E) ∧
        fderiv ℝ (F x).symm 0 = ((A x).symm : E →L[ℝ] E) ∧
        LipschitzWith δ.toNNReal (fun v => F x v - A x v) ∧
        LipschitzWith δ.toNNReal (fun v => (F x).symm v - (A x).symm v) ∧
        (∀ p q, ‖fderiv ℝ (F x) p - fderiv ℝ (F x) q‖ ≤ δ * ‖p - q‖ ^ (β / 2)) ∧
        ∀ p q, ‖fderiv ℝ (F x) p - fderiv ℝ (F x) q‖ ≤
          (1 + 8 * (bumpC1 E + bumpC2 E) * (2 : ℝ) ^ β) * (B * K x) * ‖p - q‖ ^ β := by
  let α := β / 2
  have hα : 0 < α := by dsimp [α]; positivity
  let C₁ := ((1 + 2 * bumpC1nn E : ℝ≥0) : ℝ) * B * (2 : ℝ) ^ β
  let C₂ := ((4 : ℝ) ^ α + 8 * (bumpC1 E + bumpC2 E) * (2 : ℝ) ^ β) * B
  have hC₁ : 0 ≤ C₁ := by positivity
  have hC₂ : 0 ≤ C₂ := by
    have := bumpC1_nonneg E
    have := bumpC2_nonneg E
    dsimp [C₂]
    positivity
  have hcont₁ : ContinuousAt (fun t : ℝ => C₁ * t ^ β) 0 :=
    continuousAt_const.mul (Real.continuousAt_rpow_const _ _ (Or.inr hβ.le))
  have hcont₂ : ContinuousAt (fun t : ℝ => C₂ * t ^ α) 0 :=
    continuousAt_const.mul (Real.continuousAt_rpow_const _ _ (Or.inr hα.le))
  have hnear₁ : ∀ᶠ t : ℝ in 𝓝 0, C₁ * t ^ β < δ :=
    hcont₁.eventually_lt_const (by simp [Real.zero_rpow hβ.ne', hδ])
  have hnear₂ : ∀ᶠ t : ℝ in 𝓝 0, 2 * (G : ℝ) ^ 2 * (C₁ * t ^ β) < δ :=
    (hcont₁.const_mul _).eventually_lt_const (by simp [Real.zero_rpow hβ.ne', hδ])
  have hnear₃ : ∀ᶠ t : ℝ in 𝓝 0, C₁ * t ^ β * (G : ℝ) < 1 / 2 :=
    (hcont₁.mul_const _).eventually_lt_const (by simp [Real.zero_rpow hβ.ne'])
  have hnear₄ : ∀ᶠ t : ℝ in 𝓝 0, C₂ * t ^ α < δ :=
    hcont₂.eventually_lt_const (by simp [Real.zero_rpow hα.ne', hδ])
  obtain ⟨r, hr, hr'⟩ := Metric.mem_nhds_iff.mp
    (hnear₁.and (hnear₂.and (hnear₃.and hnear₄)))
  let ρ₀ := min (r / 2) (min 1 (s / 2))
  have hρ₀ : 0 < ρ₀ := by dsimp [ρ₀]; positivity
  have hb : ρ₀ ∈ ball (0 : ℝ) r := by
    have hle := min_le_left (r / 2) (min 1 (s / 2))
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos hρ₀]
    change ρ₀ ≤ r / 2 at hle
    linarith
  have hsmall := hr' hb
  obtain ⟨ρ, hρm, hρ, hρT, hρK⟩ :=
    exists_tempered_radius T hKm hKone hα (show 0 ≤ (1 : ℝ) from zero_le_one) hρ₀ hσF hσB
  have hρOne (x : X) : ρ x ≤ 1 :=
    (hρ x).2.trans ((min_le_right _ _).trans (min_le_left _ _))
  refine ⟨ρ, hρm, ?_, ?_, ?_⟩
  · intro x
    refine ⟨(hρ x).1, (hρ x).2.trans (min_le_right _ _), ?_⟩
    have hpow : ρ x ≤ ρ x ^ α := by
      calc
        ρ x = ρ x ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ ρ x ^ α := Real.rpow_le_rpow_of_exponent_ge (hρ x).1 (hρOne x)
          (by change β / 2 ≤ 1; linarith)
    calc
      K x * ρ x ≤ K x * ρ x ^ α := mul_le_mul_of_nonneg_left hpow (zero_le_one.trans (hKone x))
      _ = ρ₀ ^ α := by simpa only [Real.rpow_one] using hρK x
      _ ≤ 1 := by
        simpa only [Real.one_rpow] using Real.rpow_le_rpow hρ₀.le
          ((min_le_right _ _).trans (min_le_left _ _) : ρ₀ ≤ 1) hα.le
  · intro x
    simpa only [α, one_div, div_eq_mul_inv, one_mul] using hρT x
  · have hLocal (x : R) : ∃ F : E ≃ₜ E,
        (∀ v ∈ closedBall (0 : E) (ρ x), F v = f x v) ∧
        ContDiff ℝ 1 (F : E → E) ∧ ContDiff ℝ 1 (F.symm : E → E) ∧ F 0 = 0 ∧
        fderiv ℝ F 0 = (A x : E →L[ℝ] E) ∧
        fderiv ℝ F.symm 0 = ((A x).symm : E →L[ℝ] E) ∧
        LipschitzWith δ.toNNReal (fun v => F v - A x v) ∧
        LipschitzWith δ.toNNReal (fun v => F.symm v - (A x).symm v) ∧
        (∀ p q, ‖fderiv ℝ F p - fderiv ℝ F q‖ ≤ δ * ‖p - q‖ ^ (β / 2)) ∧
        ∀ p q, ‖fderiv ℝ F p - fderiv ℝ F q‖ ≤
          (1 + 8 * (bumpC1 E + bumpC2 E) * (2 : ℝ) ^ β) * (B * K x) * ‖p - q‖ ^ β := by
      let g (v : E) := f x v - A x v
      let H : ℝ≥0 := ⟨B * K x, mul_nonneg hB (zero_le_one.trans (hKone x))⟩
      have hsub : closedBall (0 : E) (2 * ρ x) ⊆ closedBall (0 : E) s := by
        have hle : ρ x ≤ s / 2 := (hρ x).2.trans ((min_le_right _ _).trans (min_le_right _ _))
        exact closedBall_subset_closedBall (by linarith)
      have hg (p : E) (hp : p ∈ closedBall (0 : E) (2 * ρ x)) : ContDiffAt ℝ 1 g p :=
        (hC x p (hsub hp)).sub (A x).contDiff.contDiffAt
      have hg₀ : g 0 = 0 := by simp [g, h₀]
      have hgD₀ : fderiv ℝ g 0 = 0 := by
        exact ((hLin x).sub (A x).toContinuousLinearMap.hasFDerivAt).fderiv.trans (sub_self _)
      have hgh (p : E) (hp : p ∈ closedBall (0 : E) (2 * ρ x)) (q : E)
          (hq : q ∈ closedBall (0 : E) (2 * ρ x)) :
          ‖fderiv ℝ g p - fderiv ℝ g q‖ ≤ (H : ℝ) * ‖p - q‖ ^ β := by
        have hDer (v : E) (hv : v ∈ closedBall (0 : E) (2 * ρ x)) :
            fderiv ℝ g v = fderiv ℝ (f x) v - (A x : E →L[ℝ] E) :=
          (((hC x v (hsub hv)).differentiableAt one_ne_zero).hasFDerivAt.sub
            (A x).toContinuousLinearMap.hasFDerivAt).fderiv
        rw [hDer p hp, hDer q hq, sub_sub_sub_cancel_right]
        exact hHolder x p (hsub hp) q (hsub hq)
      let e : ℝ≥0 := ⟨H * (2 * ρ x) ^ β, by have := (hρ x).1; positivity⟩
      let L := (1 + 2 * bumpC1nn E) * e
      have hrp : K x * ρ x ^ α = ρ₀ ^ α := by simpa only [Real.rpow_one] using hρK x
      have hP (t : ℝ) (ht : 0 < t) : t ^ β = t ^ α * t ^ α := by
        rw [← Real.rpow_add ht, show α + α = β by dsimp [α]; ring]
      have hScaled : K x * ρ x ^ β ≤ ρ₀ ^ β := by
        rw [hP _ (hρ x).1, hP _ hρ₀, ← mul_assoc, hrp]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hρ x).1.le (hρ x).2 hα.le)
          (Real.rpow_nonneg hρ₀.le _)
      have hL : (L : ℝ) ≤ C₁ * ρ₀ ^ β := by
        change (((1 + 2 * bumpC1nn E : ℝ≥0) : ℝ)) * ((B * K x) * (2 * ρ x) ^ β) ≤ _
        rw [Real.mul_rpow (by norm_num) (hρ x).1.le]
        have h := mul_le_mul_of_nonneg_left hScaled (mul_nonneg hC₁ (by norm_num : 0 ≤ (1 : ℝ)))
        rw [mul_one] at h
        dsimp only [C₁] at h ⊢
        convert h using 1
        ring
      have hL₁ : L ≤ δ.toNNReal := by
        exact_mod_cast (hL.trans hsmall.1.le).trans_eq (Real.coe_toNNReal _ hδ.le).symm
      have hL₂ : 2 * G ^ 2 * L ≤ δ.toNNReal := by
        exact_mod_cast ((mul_le_mul_of_nonneg_left hL (by positivity : 0 ≤ 2 * (G : ℝ) ^ 2)).trans
          hsmall.2.1.le).trans_eq (Real.coe_toNNReal _ hδ.le).symm
      have hSmall : (L : ℝ) * (G : ℝ) ≤ 1 / 2 :=
        (mul_le_mul_of_nonneg_right hL G.coe_nonneg).trans hsmall.2.2.1.le
      obtain ⟨F, hmatch, hF, hFinv, hzero, hDF, hDInv, hLip, hHold, hFull⟩ :=
        exists_homeomorph_smoothCutoff_of_holder (A x) (hρ x).1 hg hg₀ hgD₀ (hG x) hβ hβ' hgh hSmall
      refine ⟨F, fun v hv => (hmatch v hv).trans (by dsimp [g]; abel),
        hF, hFinv, hzero, hDF, hDInv, hLip.1.weaken hL₁, hLip.2.weaken hL₂, ?_, hFull⟩
      intro p q
      have hCoef : ((4 : ℝ) ^ α + 8 * (bumpC1 E + bumpC2 E) * (2 : ℝ) ^ β) *
          (H : ℝ) * ρ x ^ α = C₂ * ρ₀ ^ α := by
        change _ * (B * K x) * ρ x ^ α = _
        calc
          _ = C₂ * (K x * ρ x ^ α) := by dsimp [C₂]; ring
          _ = _ := by rw [hrp]
      exact (hHold p q).trans (mul_le_mul_of_nonneg_right (hCoef.trans_le hsmall.2.2.2.le)
        (Real.rpow_nonneg (norm_nonneg _) _))
    choose F hF using hLocal
    exact ⟨F, hF⟩

end RenormalisationCLT.PesinCharts
