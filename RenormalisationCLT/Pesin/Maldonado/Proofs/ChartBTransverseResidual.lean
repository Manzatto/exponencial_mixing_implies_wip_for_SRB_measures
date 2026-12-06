import RenormalisationCLT.Pesin.Maldonado.Basic

/-! Finite-orbit comparison of tangent slopes using the centre-stable residual
with respect to one invariant graph. -/

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado

variable {du ds : ℕ}

/-- The vertical displacement of a vector from a horizontal plane with slope L. -/
def slopeResidual (L : Eu du →L[ℝ] Eu ds) : Coord du ds →L[ℝ] Eu ds :=
  ContinuousLinearMap.snd ℝ (Eu du) (Eu ds) - L.comp (ContinuousLinearMap.fst ℝ (Eu du) (Eu ds))

@[simp] theorem slopeResidual_apply (L : Eu du →L[ℝ] Eu ds) (p : Coord du ds) :
    slopeResidual L p = p.2 - L p.1 := rfl

theorem norm_slopeResidual_le (L : Eu du →L[ℝ] Eu ds) :
    ‖slopeResidual L‖ ≤ 1 + ‖L‖ := by
  unfold slopeResidual
  exact (norm_sub_le _ _).trans (add_le_add (ContinuousLinearMap.norm_snd_le _ _ _)
    ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_fst_le _ _ _))))

/-- Invariance of the reference graph eliminates its horizontal component.
Only the centre-stable expansion and the derivative difference enter the
residual of a vector transported by the second derivative. -/
theorem norm_slopeResidual_step
    {L₀ L₁ : Eu du →L[ℝ] Eu ds} {Λ b δ : ℝ} (hL : ‖L₀‖ ≤ Λ)
    {A D D' : Coord du ds →L[ℝ] Coord du ds}
    (hA : ∀ s, (A (0, s)).1 = 0 ∧ ‖(A (0, s)).2‖ ≤ b * ‖s‖)
    (hD : ‖D - A‖ ≤ δ) (hInv : ∀ u, slopeResidual L₀ (D (u, L₁ u)) = 0)
    (v : Coord du ds) :
    ‖slopeResidual L₀ (D' v)‖ ≤
      (b + (1 + Λ) * δ) * ‖slopeResidual L₁ v‖ + (1 + Λ) * ‖D' - D‖ * ‖v‖ := by
  let w : Coord du ds := (0, slopeResidual L₁ v)
  let g : Coord du ds := (v.1, L₁ v.1)
  have hg : v = g + w := by
    apply Prod.ext
    · simp [g, w]
    · simp [g, w]
  have hv' : D' v = D v + (D' - D) v := by simp
  have hEq : slopeResidual L₀ (D' v) =
      slopeResidual L₀ (A w) + slopeResidual L₀ ((D - A) w) + slopeResidual L₀ ((D' - D) v) := by
    have hh : slopeResidual L₀ (D v) = slopeResidual L₀ (D w) := by
      rw [hg, map_add, map_add, hInv, zero_add]
    rw [hv', map_add, hh]
    simp
    abel
  have hA' : ‖slopeResidual L₀ (A w)‖ ≤ b * ‖slopeResidual L₁ v‖ := by
    obtain ⟨hZero, hBound⟩ := hA (slopeResidual L₁ v)
    dsimp only [w]
    rw [slopeResidual_apply, hZero, map_zero, sub_zero]
    exact hBound
  have hR : ‖slopeResidual L₀‖ ≤ 1 + Λ :=
    (norm_slopeResidual_le L₀).trans (add_le_add le_rfl hL)
  have hR0 : 0 ≤ 1 + Λ := (norm_nonneg _).trans hR
  have hBnd (P : Coord du ds →L[ℝ] Coord du ds) (z : Coord du ds) :
      ‖slopeResidual L₀ (P z)‖ ≤ (1 + Λ) * ‖P‖ * ‖z‖ := by
    exact (((slopeResidual L₀).comp P).le_opNorm z).trans (mul_le_mul_of_nonneg_right
      ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right hR (norm_nonneg _))) (norm_nonneg _))
  have hw : ‖w‖ = ‖slopeResidual L₁ v‖ := by simp [w, Prod.norm_def]
  rw [hEq]
  calc
    _ ≤ ‖slopeResidual L₀ (A w)‖ + ‖slopeResidual L₀ ((D - A) w)‖ +
        ‖slopeResidual L₀ ((D' - D) v)‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ b * ‖slopeResidual L₁ v‖ + (1 + Λ) * δ * ‖slopeResidual L₁ v‖ +
        (1 + Λ) * ‖D' - D‖ * ‖v‖ := by
      refine add_le_add (add_le_add hA' ((hBnd _ _).trans ?_)) (hBnd _ _)
      rw [hw]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hD hR0) (norm_nonneg _)
    _ = _ := by ring

/-- A finite recurrence with positive errors can be estimated without
dividing by a spectral constant. -/
theorem slope_residual_recurrence_bound (F : ℕ → ℝ) {k E : ℝ}
    (hk : 0 ≤ k) (hE : 0 ≤ E) (N : ℕ)
    (hStep : ∀ i < N, F i ≤ k * F (i + 1) + E) :
    F 0 ≤ k ^ N * F N + (k + 1) ^ N * E := by
  induction N generalizing F with
  | zero => simpa only [pow_zero, one_mul] using le_add_of_nonneg_right hE
  | succ N ih =>
    have hTail := ih (fun i => F (i + 1)) (fun i hi => hStep (i + 1) (by omega))
    have hpow : 1 ≤ (k + 1) ^ N :=
      one_le_pow₀ (by linarith : 1 ≤ k + 1)
    calc
      _ ≤ k * F (0 + 1) + E := hStep 0 (Nat.zero_lt_succ _)
      _ ≤ k * (k ^ N * F (N + 1) + (k + 1) ^ N * E) + E :=
        add_le_add (mul_le_mul_of_nonneg_left hTail hk) le_rfl
      _ ≤ k * (k ^ N * F (N + 1) + (k + 1) ^ N * E) + (k + 1) ^ N * E := by
        apply add_le_add le_rfl
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hpow hE
      _ = _ := by rw [pow_succ, pow_succ]; ring

/-- If the backward vector decays, the initial residual has a finite-past
error decreasing exponentially and a tracking error from the derivative
differences along that same finite past. -/
theorem norm_slopeResidual_finite_orbit
    {L : ℕ → Eu du →L[ℝ] Eu ds} {v : ℕ → Coord du ds}
    {A D D' : ℕ → Coord du ds →L[ℝ] Coord du ds}
    {Λ b δ H q C G d : ℝ} (hΛ : 0 ≤ Λ) (hb : 0 ≤ b) (hδ : 0 ≤ δ)
    (hH : 0 ≤ H) (hq : q ∈ Set.Icc 0 1) (hC : 0 ≤ C) (hG : 1 ≤ G) (hd : 0 ≤ d)
    (N : ℕ) (hL : ∀ i ≤ N, ‖L i‖ ≤ Λ)
    (hA : ∀ i < N, ∀ s, (A i (0, s)).1 = 0 ∧ ‖(A i (0, s)).2‖ ≤ b * ‖s‖)
    (hD : ∀ i < N, ‖D i - A i‖ ≤ δ)
    (hInv : ∀ i < N, ∀ u, slopeResidual (L i) (D i (u, L (i + 1) u)) = 0)
    (hTrack : ∀ i < N, ‖D' i - D i‖ ≤ C * G ^ i * d)
    (hOrbit : ∀ i < N, D' i (v (i + 1)) = v i)
    (hDecay : ∀ i ≤ N, ‖v i‖ ≤ H * q ^ i) :
    let k := b + (1 + Λ) * δ
    ‖slopeResidual (L 0) (v 0)‖ ≤
      (1 + Λ) * H * (k * q) ^ N + (1 + Λ) * C * H * ((k + 1) * G) ^ N * d := by
  dsimp only
  let k := b + (1 + Λ) * δ
  let E := (1 + Λ) * C * G ^ N * d * H
  let F (i : ℕ) := ‖slopeResidual (L i) (v i)‖
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have hG0 : 0 ≤ G := zero_le_one.trans hG
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hStep (i : ℕ) (hi : i < N) : F i ≤ k * F (i + 1) + E := by
    have hv : ‖v (i + 1)‖ ≤ H :=
      (hDecay (i + 1) (by omega)).trans (mul_le_of_le_one_right hH (pow_le_one₀ hq.1 hq.2))
    have hTrack' : ‖D' i - D i‖ ≤ C * G ^ N * d :=
      (hTrack i hi).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hG hi.le) hC) hd)
    have hh := norm_slopeResidual_step (D' := D' i) (hL i hi.le) (hA i hi)
      (hD i hi) (hInv i hi) (v (i + 1))
    rw [hOrbit i hi] at hh
    have hNonneg : 0 ≤ 1 + Λ := by positivity
    have hMul := mul_le_mul_of_nonneg_left hTrack' hNonneg
    have hError : (1 + Λ) * ‖D' i - D i‖ * ‖v (i + 1)‖ ≤ E := by
      simpa only [E, mul_assoc] using mul_le_mul hMul hv (norm_nonneg _) (by positivity)
    exact hh.trans (add_le_add le_rfl
      hError)
  have hFN : F N ≤ (1 + Λ) * (H * q ^ N) := by
    have hh := (slopeResidual (L N)).le_opNorm (v N)
    exact hh.trans (mul_le_mul ((norm_slopeResidual_le (L N)).trans (add_le_add le_rfl (hL N le_rfl)))
      (hDecay N le_rfl) (norm_nonneg _) (by positivity))
  calc
    F 0 ≤ k ^ N * F N + (k + 1) ^ N * E :=
      slope_residual_recurrence_bound F hk hE N hStep
    _ ≤ k ^ N * ((1 + Λ) * (H * q ^ N)) + (k + 1) ^ N * E :=
      add_le_add (mul_le_mul_of_nonneg_left hFN (pow_nonneg hk _)) le_rfl
    _ = _ := by rw [mul_pow, mul_pow]; dsimp [E]; ring

end RenormalisationCLT.Pesin.Maldonado
