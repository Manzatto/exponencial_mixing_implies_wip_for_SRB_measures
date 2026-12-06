import RenormalisationCLT.Pesin.Regularity.RescaledNonlinearHolder

/-! Backward trajectories eventually use the region where the cutoff
agrees with the original remainder. -/

open Set Filter Function Metric
open scoped ContDiff Topology

namespace RenormalisationCLT.PesinCore

open PesinUnstable.Charts

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

set_option maxHeartbeats 1600000 in
/-- For sufficiently late backward indices, the rescaled ball lies inside
the uncut region. The finitely many remaining coordinate operators are
locally Hölder on their bounded input balls. -/
theorem exists_uniform_rescaled_holder_of_tempered_radius {k : ℕ} (hk : 2 ≤ k)
    {f raw : ℕ → E → E} {ρ : ℕ → ℝ} {ρ₀ γ δ ε α B : ℝ}
    (hγ : 0 < γ) (hδ : δ < γ) (hε : ε < γ) (hα : α ∈ Ioc (0 : ℝ) 1)
    (hρ₀ : 0 < ρ₀) (hRadius : ∀ i : ℕ, ρ₀ * Real.exp (-δ * i) ≤ ρ i)
    (hF : ∀ i x, ContDiffLocHolderAt k α (f i) x) (hB : 0 ≤ B)
    (hEq : ∀ i, EqOn (f i) (raw i) (ball 0 (ρ i)))
    (hRaw : ∀ i, HolderOn (iteratedFDeriv ℝ k (raw i)) (ball 0 (ρ i))
      (B * Real.exp (ε * i)) α) :
    let g (i : ℕ) (x : E) := Real.exp (γ * i) • f i (Real.exp (-(γ * (i + 1))) • x)
    ∀ R > 0, ∃ H ≥ (0 : ℝ), ∀ i, HolderOn (iteratedFDeriv ℝ k (g i)) (ball 0 R) H α := by
  let C (i : ℕ) := Real.exp (-(γ * (i + 1)))
  let g (i : ℕ) (x : E) := Real.exp (γ * i) • f i (C i • x)
  change ∀ R > 0, ∃ H ≥ (0 : ℝ), ∀ i, HolderOn (iteratedFDeriv ℝ k (g i)) (ball 0 R) H α
  have hC₀ (i : ℕ) : 0 < C i := Real.exp_pos _
  have hC₁ (i : ℕ) : C i ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have hα' : α ∈ Icc (0 : ℝ) 1 := ⟨hα.1.le, hα.2⟩
  have hLoc (i : ℕ) (x : E) : ContDiffLocHolderAt k α (g i) x := by
    let l (x : E) := C i • x
    let r (x : E) := Real.exp (γ * i) • x
    have hl : ∀ s : ℕ∞ω, ContDiff ℝ s l := fun _ => contDiff_id.const_smul _
    have hr : ∀ s : ℕ∞ω, ContDiff ℝ s r := fun _ => contDiff_id.const_smul _
    have hL : ContDiffLocHolderAt k α l x :=
      ContDiffLocHolderAt.from_contDiffAt_succ hα.2 (hl _).contDiffAt
    have hR : ContDiffLocHolderAt k α r (f i (l x)) :=
      ContDiffLocHolderAt.from_contDiffAt_succ hα.2 (hr _).contDiffAt
    have h := ContDiffLocHolderAt.comp hα' (hF i (l x)) hL (Or.inr (hl 1).contDiffAt)
    exact ContDiffLocHolderAt.comp (f := f i ∘ l) (g := r) hα' hR h (Or.inl (hr 1).contDiffAt)
  have hCont (i : ℕ) : ContDiff ℝ k (f i) :=
    contDiff_iff_contDiffAt.mpr (fun x => (hF i x).contDiffAt)
  have hDerivative (i : ℕ) (x : E) : iteratedFDeriv ℝ k (g i) x =
      (Real.exp (γ * i) * C i ^ k) • iteratedFDeriv ℝ k (f i) (C i • x) := by
    have hInner : ContDiff ℝ k (fun w : E => f i (C i • w)) :=
      (hCont i).comp (contDiff_id.const_smul (C i))
    change iteratedFDeriv ℝ k (fun w : E => Real.exp (γ * i) • f i (C i • w)) x = _
    rw [iteratedFDeriv_const_smul_apply' hInner.contDiffAt,
      iteratedFDeriv_comp_const_smul _ (hCont i), smul_smul]
  have hScale (i : ℕ) : Real.exp (γ * i) * C i ^ k * Real.exp (ε * i) ≤ 1 := by
    have hp : C i ^ k ≤ C i ^ 2 := by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
      rw [pow_add]
      exact mul_le_of_le_one_right (pow_nonneg (hC₀ i).le _) (pow_le_one₀ (hC₀ i).le (hC₁ i))
    calc
      _ ≤ Real.exp (γ * i) * C i ^ 2 * Real.exp (ε * i) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (Real.exp_pos _).le) (Real.exp_pos _).le
      _ ≤ _ := by
        dsimp [C]
        rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, Real.exp_le_one_iff]
        push_cast
        nlinarith only [hγ, mul_nonneg (sub_nonneg.mpr hε.le) (Nat.cast_nonneg (α := ℝ) i)]
  refine exists_uniform_holderOn_ball_of_eventually hα.1
    (fun i => (contDiff_iff_contDiffAt.mpr (fun x => (hLoc i x).contDiffAt)).continuous_iteratedFDeriv le_rfl)
    (fun i x => (hLoc i x).holder) ?_
  intro R hR
  let s := Real.exp (-(γ - δ))
  have hs₀ : 0 ≤ s := (Real.exp_pos _).le
  have hs₁ : s < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hlim : Tendsto (fun i : ℕ => R * s ^ i) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hs₀ hs₁).const_mul R
  refine ⟨B, hB, (hlim.eventually_lt_const hρ₀).mono fun i hi x hx y hy => ?_⟩
  have hC (w : E) (hw : w ∈ ball (0 : E) R) : C i • w ∈ ball (0 : E) (ρ i) := by
    have hSplit : C i = Real.exp (-γ) * (s ^ i * Real.exp (-δ * i)) := by
      dsimp [C, s]
      rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    apply mem_ball_zero_iff.mpr
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hC₀ i)]
    calc
      C i * ‖w‖ < C i * R := mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hw) (hC₀ i)
      _ ≤ (R * s ^ i) * Real.exp (-δ * i) := by
        have he : Real.exp (-γ) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hγ.le)
        rw [hSplit]
        calc
          _ ≤ (s ^ i * Real.exp (-δ * i)) * R :=
            mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (by positivity) he) hR.le
          _ = _ := by ring
      _ ≤ ρ₀ * Real.exp (-δ * i) := mul_le_mul_of_nonneg_right hi.le (Real.exp_pos _).le
      _ ≤ _ := hRadius i
  have hMatch (w : E) (hw : w ∈ ball (0 : E) R) :
      iteratedFDeriv ℝ k (f i) (C i • w) = iteratedFDeriv ℝ k (raw i) (C i • w) := by
    have hNear : f i =ᶠ[𝓝 (C i • w)] raw i :=
      mem_of_superset (isOpen_ball.mem_nhds (hC w hw)) (hEq i)
    exact (hNear.iteratedFDeriv ℝ k).self_of_nhds
  have hBound := hRaw i _ (hC x hx) _ (hC y hy)
  have hShrink : ‖C i • x - C i • y‖ ≤ ‖x - y‖ := by
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (hC₀ i)]
    exact mul_le_of_le_one_left (norm_nonneg _) (hC₁ i)
  rw [hDerivative, hDerivative, hMatch x hx, hMatch y hy, ← smul_sub, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc
    _ ≤ (Real.exp (γ * i) * C i ^ k) *
        (B * Real.exp (ε * i) * ‖C i • x - C i • y‖ ^ α) :=
      mul_le_mul_of_nonneg_left hBound (by positivity)
    _ = B * (Real.exp (γ * i) * C i ^ k * Real.exp (ε * i)) * ‖C i • x - C i • y‖ ^ α := by ring
    _ ≤ _ := mul_le_mul (mul_le_of_le_one_right hB (hScale i))
      (Real.rpow_le_rpow (norm_nonneg _) hShrink hα.1.le)
      (Real.rpow_nonneg (norm_nonneg _) _) hB

namespace DominatedSystem

variable {U S : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [CompleteSpace S]

/-- The graph inherits fractional regularity when the last derivative
has a uniform Hölder bound in the actual rescaled coordinates. -/
theorem contDiffLocHolderAt_graphMap_of_scaledHolder {k : ℕ} (hk : 1 ≤ k)
    {sys : DominatedSystem U S} (r : sys.Rate) (n : ℤ)
    (hγ : 0 < r.γ) {ε α : ℝ} (hε : ε < r.γ) (hα : α ∈ Icc (0 : ℝ) 1)
    (hf : ∀ m, ContDiff ℝ (k + 1 : ℕ) (sys.h m)) (hD0 : ∀ m, fderiv ℝ (sys.h m) 0 = 0)
    (hTemp : ∀ R > 0, ∃ H : ℕ → ℝ, (∀ j, 0 ≤ H j) ∧
      ∀ j, 2 ≤ j → j ≤ k + 1 → ∀ i : ℕ, ∀ x : U × S, ‖x‖ < R →
        ‖iteratedFDeriv ℝ j (sys.h (n - i - 1)) x‖ ≤ H j * Real.exp (ε * i))
    (hHolder : ∀ R > 0, ∃ H ≥ (0 : ℝ), ∀ i : ℕ,
      HolderOn (iteratedFDeriv ℝ (k + 1) (scaledH (sys := sys) r.γ n i)) (ball 0 R) H α)
    (u : U) : ContDiffLocHolderAt (k + 1) α (graphMap r n) u := by
  let f (i : ℕ) := sys.h (n - i - 1)
  have hm : 2 ≤ k + 1 := Nat.succ_le_succ hk
  obtain ⟨hScaled, hBound⟩ := exists_summable_expRescale_derivatives hm f
    (fun _ => hf _) (fun _ => sys.h_zero _) (fun _ => hD0 _) hγ hε hTemp
  let d := sys.rescaled r n
  obtain ⟨N, hN, he⟩ := exists_contDiff_coordinatewise d.nonlinear hScaled hBound
  have hHolder' (R : ℝ) (hR : 0 < R) : ∃ H ≥ (0 : ℝ), ∀ i : ℕ, ∀ x y : U × S,
      ‖x‖ < R → ‖y‖ < R →
      ‖iteratedFDeriv ℝ (k + 1) (d.nonlinear i) x -
        iteratedFDeriv ℝ (k + 1) (d.nonlinear i) y‖ ≤ H * ‖x - y‖ ^ α := by
    obtain ⟨H, hH, hB⟩ := hHolder R hR
    exact ⟨H, hH, fun i x y hx hy => hB i x (mem_ball_zero_iff.mpr hx) y (mem_ball_zero_iff.mpr hy)⟩
  have hNholder (z : _) : ContDiffLocHolderAt (k + 1) α N z :=
    ⟨hN.contDiffAt, locHolder_iteratedFDeriv_coordinatewise hα.1 hScaled hN he hHolder' z⟩
  exact d.contDiffLocHolderAt_graph_of_coordinatewise hα hNholder he u

end DominatedSystem

end RenormalisationCLT.PesinCore
