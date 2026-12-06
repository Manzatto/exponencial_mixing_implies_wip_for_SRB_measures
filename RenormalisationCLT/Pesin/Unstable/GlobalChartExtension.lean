import RenormalisationCLT.Pesin.Unstable.SmoothCutoff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! Global smooth extensions of local chart maps with quantitative control of their inverses. -/

noncomputable section
namespace RenormalisationCLT.PesinCore

open Set Metric
open scoped NNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- A small Lipschitz perturbation of a linear equivalence extends globally in both directions.
The inverse deviation has Lipschitz constant at most twice the original constant times the
square of a bound on the linear inverse. -/
theorem exists_homeomorph_add_lipschitz
    (A : E ≃L[ℝ] E) {h : E → E} (hh : ContDiff ℝ 1 h) {ε K : ℝ≥0}
    (hlip : LipschitzWith ε h) (hK : ‖(A.symm : E →L[ℝ] E)‖₊ ≤ K)
    (hε : (ε : ℝ) * K ≤ 1 / 2) :
    ∃ F : E ≃ₜ E, (∀ x, F x = A x + h x) ∧
      ContDiff ℝ 1 (F : E → E) ∧ ContDiff ℝ 1 (F.symm : E → E) ∧
      LipschitzWith (2 * K ^ 2 * ε) (fun y => F.symm y - A.symm y) := by
  have hsmall : Subsingleton E ∨ ε < ‖(A.symm : E →L[ℝ] E)‖₊⁻¹ := by
    rcases subsingleton_or_nontrivial E with hsub | hnontrivial
    · exact Or.inl hsub
    · have hA : 0 < ‖(A.symm : E →L[ℝ] E)‖₊ := by
        refine pos_iff_ne_zero.mpr fun hz => ?_
        obtain ⟨x, hx⟩ := exists_ne (0 : E)
        have hz' : (A.symm : E →L[ℝ] E) = 0 := nnNorm_eq_zero.mp hz
        apply hx
        apply A.symm.injective
        change (A.symm : E →L[ℝ] E) x = (A.symm : E →L[ℝ] E) 0
        simp [hz']
      right
      rw [← one_div, lt_div_iff₀ hA]
      exact_mod_cast (show (ε : ℝ) * ‖(A.symm : E →L[ℝ] E)‖ < 1 from
        (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hK) ε.coe_nonneg).trans_lt
          (hε.trans_lt (by norm_num)))
  let f : E → E := fun x => A x + h x
  have hf : ApproximatesLinearOn f (A : E →L[ℝ] E) univ ε := by
    intro x _ y _
    change ‖(A x + h x) - (A y + h y) - A (x - y)‖ ≤ _
    rw [map_sub, show (A x + h x) - (A y + h y) - (A x - A y) = h x - h y by abel]
    simpa only [dist_eq_norm] using hlip.dist_le_mul x y
  let F := hf.toHomeomorph f hsmall
  have hF : ∀ x, F x = A x + h x := fun _ => rfl
  have hsmooth : ContDiff ℝ 1 (F : E → E) := A.contDiff.add hh
  have hD (x : E) :
      HasFDerivAt F ((A : E →L[ℝ] E) + fderiv ℝ h x) x :=
    A.toContinuousLinearMap.hasFDerivAt.add ((hh.differentiable one_ne_zero x).hasFDerivAt)
  let D : E → E →L[ℝ] E := fun x => (A : E →L[ℝ] E) + fderiv ℝ h x
  have hDapprox (x : E) : ApproximatesLinearOn (D x) (A : E →L[ℝ] E) univ ε := by
    intro y _ z _
    rw [← map_sub]
    change ‖A (y - z) + (fderiv ℝ h x) (y - z) - A (y - z)‖ ≤ _
    rw [add_sub_cancel_left]
    exact ((fderiv ℝ h x).le_opNorm _).trans <|
      mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hlip) (norm_nonneg _)
  let FD (x : E) : E ≃L[ℝ] E :=
    ContinuousLinearEquiv.ofBijective (D x)
      (LinearMap.ker_eq_bot.mpr ((hDapprox x).toHomeomorph (D x) hsmall).injective)
      (LinearMap.range_eq_top.mpr ((hDapprox x).surjective hsmall))
  have hinverseSmooth : ContDiff ℝ 1 (F.symm : E → E) :=
    F.contDiff_symm (f₀' := FD) (fun x => by
      simpa only [FD, ContinuousLinearEquiv.coe_ofBijective] using hD x) hsmooth
  have hAlip : LipschitzWith K A.symm :=
    (ContinuousLinearMap.opNorm_le_iff_lipschitzWith.mp (NNReal.coe_le_coe.mpr hK) : LipschitzWith K
      (A.symm : E →L[ℝ] E))
  have hFlips : LipschitzWith (2 * K) (F.symm : E → E) := by
    refine LipschitzWith.of_dist_le_mul fun u v => ?_
    have hAid (y : E) : A (F.symm y) = y - h (F.symm y) := by
      calc
        A (F.symm y) = F (F.symm y) - h (F.symm y) := by rw [hF, add_sub_cancel_right]
        _ = _ := by rw [F.apply_symm_apply]
    have hcontrol := hAlip.dist_le_mul (A (F.symm u)) (A (F.symm v))
    change dist (A.symm (A (F.symm u))) (A.symm (A (F.symm v))) ≤ _ at hcontrol
    rw [A.symm_apply_apply, A.symm_apply_apply, hAid u, hAid v,
      dist_eq_norm (u - h (F.symm u)) (v - h (F.symm v))] at hcontrol
    have hsub : u - h (F.symm u) - (v - h (F.symm v)) =
        (u - v) - (h (F.symm u) - h (F.symm v)) := by abel
    have hbound : dist (F.symm u) (F.symm v) ≤
        (K : ℝ) * (dist u v + (ε : ℝ) * dist (F.symm u) (F.symm v)) := by
      refine (show dist (F.symm u) (F.symm v) ≤ _ from hcontrol).trans ?_
      rw [hsub, dist_eq_norm u v]
      exact mul_le_mul_of_nonneg_left
        ((norm_sub_le _ _).trans (add_le_add le_rfl
          (by simpa only [dist_eq_norm (h (F.symm u)) (h (F.symm v))] using
            hlip.dist_le_mul (F.symm u) (F.symm v))))
        K.coe_nonneg
    push_cast
    nlinarith only [hbound, mul_le_mul_of_nonneg_right hε (dist_nonneg (x := F.symm u) (y := F.symm v))]
  have hdev (y : E) : F.symm y - A.symm y = -(A.symm (h (F.symm y))) := by
    have hy : A.symm y = F.symm y + A.symm (h (F.symm y)) := by
      calc
        A.symm y = A.symm (F (F.symm y)) := by rw [F.apply_symm_apply]
        _ = _ := by rw [hF, map_add, A.symm_apply_apply]
    rw [hy]
    abel
  refine ⟨F, hF, hsmooth, hinverseSmooth, ?_⟩
  simp_rw [hdev]
  convert ((hAlip.comp (hlip.comp hFlips)).neg :
    LipschitzWith (K * (ε * (2 * K))) (fun y => -(A.symm (h (F.symm y))))) using 1
  · ring
  · rfl

/-- A local chart transition with a controlled nonlinear part has a global smooth
extension agreeing on the inner ball. Its derivative has a global Hölder bound, and
the linearizations of the two directions are the original linear map and its inverse. -/
theorem exists_homeomorph_smoothCutoff [FiniteDimensional ℝ E]
    (A : E ≃L[ℝ] E) {ρ : ℝ} (hρ : 0 < ρ) {g : E → E}
    (hg : ∀ x ∈ closedBall (0 : E) (2 * ρ), ContDiffAt ℝ 1 g x)
    (hg0 : g 0 = 0) (hgD0 : fderiv ℝ g 0 = 0) {ε K : ℝ≥0}
    (hK : ‖(A.symm : E →L[ℝ] E)‖₊ ≤ K)
    (hε : (((1 + 2 * bumpC1nn E) * ε : ℝ≥0) : ℝ) * K ≤ 1 / 2)
    (hgD : ∀ x ∈ closedBall (0 : E) (2 * ρ), ‖fderiv ℝ g x‖ ≤ ε)
    {H β : ℝ} (hH0 : 0 ≤ H) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hH : ∀ x ∈ closedBall (0 : E) (2 * ρ), ∀ y ∈ closedBall (0 : E) (2 * ρ),
      ‖fderiv ℝ g x - fderiv ℝ g y‖ ≤ H * ‖x - y‖ ^ β) :
    ∃ F : E ≃ₜ E,
      (∀ x ∈ closedBall (0 : E) ρ, F x = A x + g x) ∧
      ContDiff ℝ 1 (F : E → E) ∧ ContDiff ℝ 1 (F.symm : E → E) ∧ F 0 = 0 ∧
      fderiv ℝ F 0 = (A : E →L[ℝ] E) ∧
      fderiv ℝ F.symm 0 = (A.symm : E →L[ℝ] E) ∧
      LipschitzWith ((1 + 2 * bumpC1nn E) * ε) (fun x => F x - A x) ∧
      LipschitzWith (2 * K ^ 2 * ((1 + 2 * bumpC1nn E) * ε))
        (fun y => F.symm y - A.symm y) ∧
      (∀ x y, ‖fderiv ℝ F x - fderiv ℝ F y‖ ≤
        (H + 8 * (bumpC1 E + bumpC2 E) * ε / ρ ^ β) * ‖x - y‖ ^ β) ∧
      ∀ x, F x = A x + smoothCutoff ρ g x := by
  have hsmooth := contDiff_smoothCutoff hρ hg
  have hlip := lipschitzWith_smoothCutoff hρ hg hg0 hgD
  obtain ⟨F, hF, hsmoothF, hsmoothInv, hlipInv⟩ :=
    exists_homeomorph_add_lipschitz A hsmooth hlip hK hε
  have hlocal (x : E) (hx : x ∈ closedBall (0 : E) ρ) : F x = A x + g x := by
    rw [hF, smoothCutoff_eq hρ (mem_closedBall_zero_iff.mp hx)]
  have hF0 : F 0 = 0 := by rw [hlocal 0 (mem_closedBall_self hρ.le), map_zero, hg0, add_zero]
  have hd0 : fderiv ℝ (smoothCutoff ρ g) 0 = 0 := by
    rw [Filter.EventuallyEq.fderiv_eq ?_, hgD0]
    filter_upwards [ball_mem_nhds (0 : E) hρ] with x hx
    exact smoothCutoff_eq hρ (mem_ball_zero_iff.mp hx).le
  have hFD (x : E) :
      HasFDerivAt F ((A : E →L[ℝ] E) + fderiv ℝ (smoothCutoff ρ g) x) x := by
    have h := A.toContinuousLinearMap.hasFDerivAt.add
      ((hsmooth.differentiable one_ne_zero x).hasFDerivAt)
    rw [show (F : E → E) = fun y => A y + smoothCutoff ρ g y from funext hF]
    exact h
  have hFD0 : HasFDerivAt F (A : E →L[ℝ] E) 0 := by simpa only [hd0, add_zero] using hFD 0
  have hInv0 : F.symm 0 = 0 := F.symm_apply_eq.mpr hF0.symm
  have hInvD0 : HasFDerivAt F.symm (A.symm : E →L[ℝ] E) 0 := by
    apply F.toOpenPartialHomeomorph.hasFDerivAt_symm (mem_univ (0 : E))
    change HasFDerivAt F (A : E →L[ℝ] E) (F.symm 0)
    rw [hInv0]
    exact hFD0
  refine ⟨F, hlocal, hsmoothF, hsmoothInv, hF0, hFD0.fderiv, hInvD0.fderiv, ?_, hlipInv, ?_, hF⟩
  · convert hlip using 1
    ext x
    rw [hF, add_sub_cancel_left]
  · intro x y
    rw [(hFD x).fderiv, (hFD y).fderiv, add_sub_add_left_eq_sub]
    exact holder_fderiv_smoothCutoff hρ hg hg0 hgD hH0 hβ0 hβ1 hH x y


/-- A local Hölder bound with exponent `β` gives a global extension whose
`β / 2`-Hölder constant tends to zero with the chart radius. -/
theorem exists_homeomorph_smoothCutoff_of_holder [FiniteDimensional ℝ E]
    (A : E ≃L[ℝ] E) {ρ : ℝ} (hρ : 0 < ρ) {g : E → E}
    (hg : ∀ x ∈ closedBall (0 : E) (2 * ρ), ContDiffAt ℝ 1 g x)
    (hg0 : g 0 = 0) (hgD0 : fderiv ℝ g 0 = 0) {H K : ℝ≥0}
    (hK : ‖(A.symm : E →L[ℝ] E)‖₊ ≤ K) {β : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1)
    (hH : ∀ x ∈ closedBall (0 : E) (2 * ρ), ∀ y ∈ closedBall (0 : E) (2 * ρ),
      ‖fderiv ℝ g x - fderiv ℝ g y‖ ≤ H * ‖x - y‖ ^ β)
    (hsmall : let e : ℝ≥0 := ⟨H * (2 * ρ) ^ β, by positivity⟩
      (((1 + 2 * bumpC1nn E) * e : ℝ≥0) : ℝ) * K ≤ 1 / 2) :
    ∃ F : E ≃ₜ E,
      (∀ x ∈ closedBall (0 : E) ρ, F x = A x + g x) ∧
      ContDiff ℝ 1 (F : E → E) ∧ ContDiff ℝ 1 (F.symm : E → E) ∧ F 0 = 0 ∧
      fderiv ℝ F 0 = (A : E →L[ℝ] E) ∧
      fderiv ℝ F.symm 0 = (A.symm : E →L[ℝ] E) ∧
      (let e : ℝ≥0 := ⟨H * (2 * ρ) ^ β, by positivity⟩
       LipschitzWith ((1 + 2 * bumpC1nn E) * e) (fun x => F x - A x) ∧
       LipschitzWith (2 * K ^ 2 * ((1 + 2 * bumpC1nn E) * e)) (fun y => F.symm y - A.symm y)) ∧
      (∀ x y, ‖fderiv ℝ F x - fderiv ℝ F y‖ ≤
        ((4 : ℝ) ^ (β / 2) + 8 * (bumpC1 E + bumpC2 E) * (2 : ℝ) ^ β) *
          H * ρ ^ (β / 2) * ‖x - y‖ ^ (β / 2)) ∧
      ∀ x y, ‖fderiv ℝ F x - fderiv ℝ F y‖ ≤
        (1 + 8 * (bumpC1 E + bumpC2 E) * (2 : ℝ) ^ β) * H * ‖x - y‖ ^ β := by
  let ε : ℝ≥0 := ⟨H * (2 * ρ) ^ β, by positivity⟩
  let H' : ℝ := H * (4 * ρ) ^ (β / 2)
  have hε : (ε : ℝ) = H * (2 * ρ) ^ β := rfl
  have hD (x : E) (hx : x ∈ closedBall (0 : E) (2 * ρ)) : ‖fderiv ℝ g x‖ ≤ ε := by
    have hh := hH x hx 0 (mem_closedBall_self (by positivity))
    rw [hgD0, sub_zero, sub_zero] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) (mem_closedBall_zero_iff.mp hx) hβ.le) H.coe_nonneg)
  have hH' (x : E) (hx : x ∈ closedBall (0 : E) (2 * ρ))
      (y : E) (hy : y ∈ closedBall (0 : E) (2 * ρ)) :
      ‖fderiv ℝ g x - fderiv ℝ g y‖ ≤ H' * ‖x - y‖ ^ (β / 2) := by
    have hb : ‖x - y‖ ≤ 4 * ρ := by
      linarith [norm_sub_le x y, mem_closedBall_zero_iff.mp hx, mem_closedBall_zero_iff.mp hy]
    have hsub : ‖x - y‖ ^ β = ‖x - y‖ ^ (β / 2) * ‖x - y‖ ^ (β / 2) := by
      rw [← Real.rpow_add' (norm_nonneg _) (by linarith : β / 2 + β / 2 ≠ 0)]
      congr 1
      ring
    calc
      ‖fderiv ℝ g x - fderiv ℝ g y‖ ≤ H * ‖x - y‖ ^ β := hH x hx y hy
      _ = H * ‖x - y‖ ^ (β / 2) * ‖x - y‖ ^ (β / 2) := by rw [hsub, mul_assoc]
      _ ≤ H' * ‖x - y‖ ^ (β / 2) := by
        dsimp [H']
        gcongr
  obtain ⟨F, heq, hF, hInv, h0, hF0, hInv0, hLip, hLipInv, hder, hFormula⟩ :=
    exists_homeomorph_smoothCutoff A hρ hg hg0 hgD0 hK hsmall hD
      (show 0 ≤ H' by positivity) (show 0 ≤ β / 2 by positivity) (by linarith) hH'
  refine ⟨F, heq, hF, hInv, h0, hF0, hInv0, ⟨hLip, hLipInv⟩, ?_, ?_⟩
  · intro x y
    refine (hder x y).trans_eq ?_
    congr 1
    dsimp [H']
    rw [hε, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) hρ.le,
      Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hρ.le,
      show ρ ^ β = (ρ ^ (β / 2)) ^ 2 by
        rw [← Real.rpow_mul_natCast hρ.le]
        congr 1
        push_cast
        ring]
    field_simp [(Real.rpow_pos_of_pos hρ (β / 2)).ne']
  · intro x y
    have hDiff (z : E) : fderiv ℝ F z =
        (A : E →L[ℝ] E) + fderiv ℝ (smoothCutoff ρ g) z := by
      rw [show (F : E → E) = _ from funext hFormula]
      exact (A.toContinuousLinearMap.hasFDerivAt.add
        (((contDiff_smoothCutoff hρ hg).differentiable one_ne_zero z).hasFDerivAt)).fderiv
    rw [hDiff x, hDiff y, add_sub_add_left_eq_sub]
    refine (holder_fderiv_smoothCutoff hρ hg hg0 hD H.coe_nonneg hβ.le hβ1 hH x y).trans_eq ?_
    congr 1
    rw [hε, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hρ.le]
    field_simp [(Real.rpow_pos_of_pos hρ β).ne']

end RenormalisationCLT.PesinCore
