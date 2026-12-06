import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Topology.MetricSpace.Lipschitz

/-! Bounded Hölder extensions preserving the modulus of continuity. -/

open Set

noncomputable section

namespace RenormalisationCLT

/-- Bounded real values on a parametrized subset of a metric space admit an
extension with the same supremum bound and Hölder seminorm. -/
theorem exists_bounded_holder_extension {X Y : Type*} [Nonempty X] [PseudoMetricSpace Y]
    (e : X → Y) (f : X → ℝ) {A K b : ℝ} (hK : 0 ≤ K) (hb : 0 < b) (hb₁ : b ≤ 1)
    (hA : ∀ x, |f x| ≤ A) (hF : ∀ x y, |f x - f y| ≤ K * dist (e x) (e y) ^ b) :
    ∃ g : Y → ℝ, (∀ x, g (e x) = f x) ∧ (∀ y, |g y| ≤ A) ∧
      ∀ x y, |g x - g y| ≤ K * dist x y ^ b := by
  let V (y : Y) := range (fun x : X => f x + K * dist y (e x) ^ b)
  let u (y : Y) := sInf (V y)
  let g (y : Y) := min A (u y)
  have hA₀ : 0 ≤ A := (abs_nonneg _).trans (hA (Classical.choice ‹Nonempty X›))
  have hV (y : Y) : (V y).Nonempty := Set.range_nonempty _
  have hLow (y : Y) (x : X) : -A ≤ f x + K * dist y (e x) ^ b :=
    (abs_le.mp (hA x)).1.trans (le_add_of_nonneg_right
      (mul_nonneg hK (Real.rpow_nonneg dist_nonneg _)))
  have hBdd (y : Y) : BddBelow (V y) := ⟨-A, by rintro _ ⟨x, rfl⟩; exact hLow y x⟩
  have hu₁ (y : Y) (x : X) : u y ≤ f x + K * dist y (e x) ^ b :=
    csInf_le (hBdd y) (mem_range_self x)
  have hu₂ (y : Y) : -A ≤ u y := le_csInf (hV y) fun _ ⟨x, hx⟩ => hx ▸ hLow y x
  have hu_eq (x : X) : u (e x) = f x := by
    apply le_antisymm
    · simpa [Real.zero_rpow hb.ne'] using hu₁ (e x) x
    · apply le_csInf (hV (e x))
      rintro _ ⟨z, rfl⟩
      have hLe : f x - f z ≤ K * dist (e x) (e z) ^ b :=
        (le_abs_self _).trans (hF x z)
      linarith
  have huDiff (x y : Y) : u x - K * dist x y ^ b ≤ u y := by
    apply le_csInf (hV y)
    rintro _ ⟨z, rfl⟩
    have hpow : dist x (e z) ^ b ≤ dist x y ^ b + dist y (e z) ^ b :=
      (Real.rpow_le_rpow dist_nonneg (dist_triangle x y (e z)) hb.le).trans
        (Real.rpow_add_le_add_rpow dist_nonneg dist_nonneg hb.le hb₁)
    have hPow := mul_le_mul_of_nonneg_left hpow hK
    rw [mul_add] at hPow
    linarith only [hPow, hu₁ x z]
  have hgDiff (x y : Y) : g x ≤ g y + K * dist x y ^ b := by
    change min A (u x) ≤ min A (u y) + K * dist x y ^ b
    rcases le_total A (u y) with hy | hy
    · rw [min_eq_left hy]
      exact (min_le_left _ _).trans (le_add_of_nonneg_right
        (mul_nonneg hK (Real.rpow_nonneg dist_nonneg _)))
    · rw [min_eq_right hy]
      exact (min_le_right _ _).trans (sub_le_iff_le_add.mp (huDiff x y))
  refine ⟨g, fun x => ?_, fun y => abs_le.mpr ⟨le_min (by linarith) (hu₂ y), min_le_left _ _⟩, ?_⟩
  · change min A (u (e x)) = f x
    rw [hu_eq, min_eq_right (abs_le.mp (hA x)).2]
  · intro x y
    have hyx := hgDiff y x
    rw [dist_comm y x] at hyx
    exact abs_le.mpr ⟨by linarith, by linarith [hgDiff x y]⟩

end RenormalisationCLT
