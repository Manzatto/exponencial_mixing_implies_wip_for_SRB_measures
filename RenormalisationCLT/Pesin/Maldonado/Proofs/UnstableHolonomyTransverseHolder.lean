import RenormalisationCLT.Pesin.Maldonado.Proofs.UnstableHolonomyGraphTransform
import RenormalisationCLT.Pesin.Maldonado.Proofs.LocalCharts

/-! Full-exponent, radius-weighted transverse slope estimates. -/

open Set MeasureTheory
open scoped ContDiff

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado

variable {M : Type*} [MetricSpace M] [MeasurableSpace M]
  {T : M ≃ₜ M} {μ : Measure M} {lam δ : ℝ} {du ds : ℕ}
  (C : LyapunovCharts T μ lam δ du ds)

/-- The projected stable rate satisfies the exponential bound used to
choose the shrinking patch sizes. -/
theorem stable_growth_le_exp_two_mul (hδ : 0 ≤ δ) : Real.exp δ + δ ≤ Real.exp (2 * δ) := by
  rw [two_mul, Real.exp_add]
  have h₁ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp δ) (Real.exp_pos δ).le
  have h₂ := mul_le_mul_of_nonneg_left (Real.one_le_exp hδ) hδ
  linarith

set_option synthInstance.maxHeartbeats 120000 in
private theorem slope_eq_of_transverseGraph_equation
    {x : M} {g h : Eu ds → Eu du} (hg : ContDiff ℝ 1 g) (hh : ContDiff ℝ 1 h)
    (hEq : ∀ a, (C.fext x (g a, a)).1 = h (C.fext x (g a, a)).2)
    {Γ : Coord du ds → (Eu ds →L[ℝ] Eu du) → Eu ds →L[ℝ] Eu du}
    (hΓ : ∀ p L, ‖L‖ ≤ 1 → fderiv ℝ (C.fext x) p ⁻¹' graphCS L = graphCS (Γ p L))
    (hNorm : ∀ b, ‖fderiv ℝ h b‖ ≤ 1) (a : Eu ds) :
    fderiv ℝ g a = Γ (g a, a) (fderiv ℝ h (C.fext x (g a, a)).2) := by
  let p (a : Eu ds) : Coord du ds := (g a, a)
  let s (a : Eu ds) := (C.fext x (p a)).2
  have hp : HasFDerivAt p ((fderiv ℝ g a).prod (ContinuousLinearMap.id ℝ (Eu ds))) a :=
    ((hg.differentiable one_ne_zero a).hasFDerivAt).prodMk (hasFDerivAt_id a)
  have hD := ((C.contDiff_fext x).differentiable one_ne_zero (p a)).hasFDerivAt.comp
    (f := p) a hp
  have hR := ((hh.differentiable one_ne_zero (s a)).hasFDerivAt.comp (f := s) a hD.snd).fderiv
  have hL := hD.fst.fderiv
  have hFs : (fun u => ((C.fext x) ∘ p) u |>.1) = h ∘ s := funext hEq
  rw [hFs, hR] at hL
  apply ContinuousLinearMap.ext
  intro w
  have hw : (fderiv ℝ g a w, w) ∈ fderiv ℝ (C.fext x) (p a) ⁻¹' graphCS (fderiv ℝ h (s a)) :=
    (congrArg (fun L : Eu ds →L[ℝ] Eu du => L w) hL).symm
  rwa [hΓ _ _ (hNorm _)] at hw

/-- Pulling back a foliation of parallel affine sections gives the full
derivative exponent on each model graph. The Hölder constant costs only the
inverse radius of the initial chart of the finite forward orbit. -/
theorem exists_fakeLeaf_holder_with_inverse_radius {β : ℝ} (hβ : β ∈ Ioc 0 1) (hlam : 0 < lam) :
    ∃ δ₀ > 0, ∀ δ ∈ Ioo 0 δ₀, ∀ (C : LyapunovCharts T μ lam δ du ds),
      HasFullHolderCharts C.toLocalLyapunovCharts β →
      ∃ H ≥ (0 : ℝ), ∀ (F : CSGraphFoliation du ds) κ,
        0 ≤ κ → 2 * δ / (1 - Real.exp (-lam + Real.sqrt δ)) + κ ≤ 1 →
        (∀ y b, ‖fderiv ℝ (F.Φ y) b‖ ≤ κ) →
        (∀ y b b', fderiv ℝ (F.Φ y) b = fderiv ℝ (F.Φ y) b') →
        ∀ x ∈ C.reg, ∀ n y, ∃ g : Eu ds → Eu du,
          ContDiff ℝ 1 g ∧ (∀ b, ‖fderiv ℝ g b‖ ≤ 1) ∧
          (∀ b b', ‖fderiv ℝ g b - fderiv ℝ g b'‖ ≤ H * (C.rad x)⁻¹ * ‖b - b'‖ ^ β) ∧
          C.fakeLeaf x n F y = {p | p.1 = g p.2} := by
  obtain ⟨δG, hδG, hGraph⟩ := exists_inverseGraphTransform_controlled_by_deriv (T := T) (μ := μ)
    (du := du) (ds := ds) hlam
  obtain ⟨_, δS, _, hδS, hSlope⟩ := fakeLeaf_graph_proof (M := M) lam hlam
  let q₀ := Real.exp (-lam / 2)
  have hq₀ : q₀ < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  refine ⟨min (min δG δS) (min ((lam / 4) ^ 2) (lam / 12)), by positivity, ?_⟩
  intro δ hδ C hFull
  obtain ⟨L, hL, hFull⟩ := hFull
  let q := Real.exp (-lam + Real.sqrt δ)
  let k := Real.exp δ + δ
  let A := (2 * L) / (1 - q₀)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hk : 1 ≤ k := (Real.one_le_exp hδ.1.le).trans (le_add_of_nonneg_right hδ.1.le)
  have hq : q * k ^ β * Real.exp δ ≤ q₀ := by
    have hδ' := hδ.2.trans_le (min_le_right _ _)
    have hS := (Real.sqrt_lt' (show 0 < lam / 4 by positivity)).mpr (hδ'.trans_le (min_le_left _ _))
    have hδSmall := hδ'.trans_le (min_le_right _ _)
    calc
      _ ≤ q * k * Real.exp δ := by
        gcongr
        exact le_trans (Real.rpow_le_rpow_of_exponent_le hk hβ.2) (by rw [Real.rpow_one])
      _ ≤ q * Real.exp (2 * δ) * Real.exp δ := by
        gcongr
        exact stable_growth_le_exp_two_mul hδ.1.le
      _ ≤ q₀ := by
        dsimp [q, q₀]
        rw [← Real.exp_add, ← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith)
  have hqr : q < 1 := by
    have hK := one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hk hβ.1.le) (Real.one_le_exp hδ.1.le)
    exact ((le_mul_of_one_le_right (Real.exp_pos _).le hK).trans (by simpa only [mul_assoc] using hq)).trans_lt hq₀
  have hDen : 0 < 1 - q₀ := sub_pos.mpr hq₀
  have hA' : q₀ * A + 2 * L = A := by dsimp [A]; field_simp [hDen.ne']; ring
  refine ⟨A, hA, fun F κ hκ hκSum hκF hAff => ?_⟩
  have hκ₁ : κ ≤ 1 :=
    (le_add_of_nonneg_left (div_nonneg (mul_nonneg (by norm_num) hδ.1.le) (sub_nonneg.mpr hqr.le))).trans hκSum
  have hGet (x : M) (hx : x ∈ C.reg) (n : ℕ) (y : Coord du ds) :
      ∃ g : Eu ds → Eu du, ContDiff ℝ 1 g ∧ (∀ a, ‖fderiv ℝ g a‖ ≤ 1) ∧
        C.fakeLeaf x n F y = {p | p.1 = g p.2} := by
    obtain ⟨g, hg, hEq, hBound⟩ := hSlope δ
      ⟨hδ.1, hδ.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))⟩
      T μ du ds C x hx n F κ hκ₁ hκF y
    refine ⟨g, hg, fun a => (hBound a).trans ?_, hEq⟩
    have hExp : Real.exp ((-lam + Real.sqrt δ) * n) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (Real.exp_le_one_iff.mp hqr.le) (Nat.cast_nonneg _))
    exact (add_le_add le_rfl (mul_le_of_le_one_left hκ hExp)).trans hκSum
  intro x hx n
  induction n generalizing x with
  | zero =>
    intro y
    exact ⟨F.Φ y, F.contDiff y, fun a => (hκF y a).trans hκ₁,
      fun a b => by
        rw [hAff y a b, sub_self, norm_zero]
        exact mul_nonneg (mul_nonneg hA (inv_nonneg.mpr (C.rad_pos _ hx).le))
          (Real.rpow_nonneg (norm_nonneg _) _), rfl⟩
  | succ n ih =>
    intro y
    obtain ⟨g, hg, hNorm, hEq⟩ := hGet x hx (n + 1) y
    obtain ⟨h, hh, hNorm', hHol, hEq'⟩ := ih (T x) ((C.apply_mem_reg_iff x).mpr hx) (C.fext x y)
    have hOrbit (a : Eu ds) : (C.fext x (g a, a)).1 = h (C.fext x (g a, a)).2 := by
      have hGraph : (g a, a) ∈ C.fakeLeaf x (n + 1) F y := by rw [hEq]; rfl
      rw [show C.fakeLeaf x (n + 1) F y = C.fext x ⁻¹' C.fakeLeaf (T x) n F (C.fext x y) by
        simp only [LyapunovCharts.fakeLeaf, LyapunovCharts.fwd_succ_first,
          Function.comp_apply, preimage_comp], mem_preimage, hEq'] at hGraph
      exact hGraph
    obtain ⟨Γ, hΓ, hEstimate⟩ := hGraph δ
      ⟨hδ.1, hδ.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))⟩ C x hx
    refine ⟨g, hg, hNorm, fun a b => ?_, hEq⟩
    let p (a : Eu ds) : Coord du ds := (g a, a)
    let s (a : Eu ds) := (C.fext x (p a)).2
    have hLp : LipschitzWith 1 g :=
      lipschitzWith_of_nnNorm_fderiv_le (hg.differentiable one_ne_zero)
        (fun z => NNReal.coe_le_coe.mp (show ‖fderiv ℝ g z‖ ≤ 1 from hNorm z))
    have hp : ‖p a - p b‖ = ‖a - b‖ := by
      have he := hLp.dist_le_mul a b
      rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm] at he
      exact max_eq_right he
    have hs : ‖s a - s b‖ ≤ k * ‖a - b‖ := by
      have hh := norm_snd_fext_sub_le C hx hδ.1.le (p a) (p b)
      rwa [hp] at hh
    have hRadius : (C.rad (T x))⁻¹ ≤ Real.exp δ * (C.rad x)⁻¹ := by
      have hr := C.rad_pos x hx
      have hh := inv_anti₀ (mul_pos (Real.exp_pos _) hr) (C.le_rad_apply x hx)
      rwa [mul_inv, Real.exp_neg, inv_inv] at hh
    have hRadPos : 0 < (C.rad x)⁻¹ := inv_pos.mpr (C.rad_pos _ hx)
    have hDiff : ‖fderiv ℝ h (s a) - fderiv ℝ h (s b)‖ ≤
        A * (Real.exp δ * (C.rad x)⁻¹) * (k ^ β * ‖a - b‖ ^ β) := by
      rw [← Real.mul_rpow (zero_le_one.trans hk) (norm_nonneg _)]
      exact (hHol _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left hRadius hA)
        (Real.rpow_le_rpow (norm_nonneg _) hs hβ.1.le) (Real.rpow_nonneg (norm_nonneg _) _) (mul_nonneg hA (mul_nonneg (Real.exp_pos _).le hRadPos.le)))
    rw [slope_eq_of_transverseGraph_equation C hg hh hOrbit hΓ hNorm' a,
      slope_eq_of_transverseGraph_equation C hg hh hOrbit hΓ hNorm' b]
    calc
      _ ≤ q * ‖fderiv ℝ h (s a) - fderiv ℝ h (s b)‖ +
          2 * ‖fderiv ℝ (C.fext x) (p a) - fderiv ℝ (C.fext x) (p b)‖ :=
        hEstimate _ _ _ _ (hNorm' _) (hNorm' _)
      _ ≤ q * (A * (Real.exp δ * (C.rad x)⁻¹) * (k ^ β * ‖a - b‖ ^ β)) +
          2 * (L * (C.rad x)⁻¹ * ‖p a - p b‖ ^ β) :=
        add_le_add (mul_le_mul_of_nonneg_left hDiff (Real.exp_pos _).le)
          (mul_le_mul_of_nonneg_left (hFull x hx _ _) (by norm_num))
      _ = (q * k ^ β * Real.exp δ * A + 2 * L) * ((C.rad x)⁻¹ * ‖a - b‖ ^ β) := by rw [hp]; ring
      _ ≤ (q₀ * A + 2 * L) * ((C.rad x)⁻¹ * ‖a - b‖ ^ β) :=
        mul_le_mul_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_right hq hA) le_rfl)
          (mul_nonneg hRadPos.le (Real.rpow_nonneg (norm_nonneg _) _))
      _ = _ := by rw [hA']; ring

end RenormalisationCLT.Pesin.Maldonado
