import RenormalisationCLT.Pesin.Charts.TemperingKernel

/-! Slowly varying chart radii absorbing powers of the Lyapunov comparison function. -/

open MeasureTheory
noncomputable section

namespace RenormalisationCLT.PesinCharts

variable {X : Type*} [MeasurableSpace X]

/-- A radius proportional to `K^(-p / α)` makes Hölder errors with coefficient `K^p`
uniform while inheriting a two-sided slow-variation estimate. -/
theorem exists_tempered_radius (T : X ≃ᵐ X) {K : X → ℝ}
    (hK : Measurable K) (hKone : ∀ x, 1 ≤ K x) {σ α p ρ : ℝ}
    (hα : 0 < α) (hp : 0 ≤ p) (hρ : 0 < ρ)
    (hforward : ∀ x, K (T x) ≤ Real.exp σ * K x)
    (hbackward : ∀ x, K (T.symm x) ≤ Real.exp σ * K x) :
    ∃ r : X → ℝ, Measurable r ∧ (∀ x, 0 < r x ∧ r x ≤ ρ) ∧
      (∀ x, Real.exp (-(σ * (p / α))) * r x ≤ r (T x) ∧
        r (T x) ≤ Real.exp (σ * (p / α)) * r x) ∧
      ∀ x, K x ^ p * r x ^ α = ρ ^ α := by
  let a := p / α
  let r := fun x : X => ρ * K x ^ (-a)
  have ha : 0 ≤ a := div_nonneg hp hα.le
  have hKpos (x : X) : 0 < K x := zero_lt_one.trans_le (hKone x)
  have hrpos (x : X) : 0 < r x :=
    mul_pos hρ (Real.rpow_pos_of_pos (hKpos x) _)
  have hrle (x : X) : r x ≤ ρ := by
    have hz : K x ^ (-a) ≤ 1 := by
      simpa using Real.rpow_le_rpow_of_nonpos (x := 1) (by norm_num) (hKone x) (neg_nonpos.mpr ha)
    exact mul_le_of_le_one_right hρ.le hz
  have hstep (x y : X) (h : K y ≤ Real.exp σ * K x) :
      Real.exp (-(σ * a)) * r x ≤ r y := by
    calc
      Real.exp (-(σ * a)) * r x = ρ * (Real.exp σ * K x) ^ (-a) := by
        dsimp only [r]
        rw [Real.mul_rpow (Real.exp_pos _).le (hKpos x).le, ← Real.exp_mul, mul_neg]
        ring
      _ ≤ r y := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (hKpos y) h (neg_nonpos.mpr ha)) hρ.le
  have hPow : Measurable (fun x => K x ^ (-a)) := hK.pow_const (-a)
  refine ⟨r, measurable_const.mul hPow, fun x => ⟨hrpos x, hrle x⟩, ?_, ?_⟩
  · intro x
    refine ⟨hstep x (T x) (hforward x), ?_⟩
    have h := hstep (T x) x (by simpa using hbackward (T x))
    rw [Real.exp_neg, ← div_eq_inv_mul] at h
    exact ((div_le_iff₀ (Real.exp_pos _)).mp h).trans_eq (mul_comm _ _)
  · intro x
    change K x ^ p * (ρ * K x ^ (-a)) ^ α = ρ ^ α
    rw [Real.mul_rpow hρ.le (Real.rpow_nonneg (hKpos x).le _),
      ← Real.rpow_mul (hKpos x).le, neg_mul, show a * α = p from div_mul_cancel₀ _ hα.ne']
    rw [← mul_assoc, mul_comm (K x ^ p) (ρ ^ α), mul_assoc,
      ← Real.rpow_add (hKpos x), add_neg_cancel, Real.rpow_zero, mul_one]

end RenormalisationCLT.PesinCharts
