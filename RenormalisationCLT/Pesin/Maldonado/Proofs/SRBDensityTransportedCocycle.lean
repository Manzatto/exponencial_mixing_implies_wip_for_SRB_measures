import RenormalisationCLT.Pesin.Maldonado.Proofs.SRBDensityCocycleBounds
import RenormalisationCLT.Pesin.Maldonado.Proofs.SRBDensityPartition
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-! Backward distortion along the forward translates of seed plaques. -/

open Filter Function MeasureTheory Metric Set
open scoped ENNReal

namespace RenormalisationCLT.Pesin.Maldonado.SRBDensityAux

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

/-- A positive forward time shift only adds a finite prefix to the
backward log-Jacobian series. -/
theorem summable_backwardLogJacTerm_iterate_of_summable
    (e : X ≃ᵐ X) (φ : X → ℝ) (x y : X) (k : ℕ)
    (h : Summable (backwardLogJacTerm e.symm φ x y)) :
    Summable (backwardLogJacTerm e.symm φ ((⇑e)^[k] x) ((⇑e)^[k] y)) := by
  apply (summable_nat_add_iff k).mp
  have hInv : LeftInverse (⇑e.symm) (⇑e) := e.symm_apply_apply
  convert h using 1
  funext n
  simp only [backwardLogJacTerm, show n + k + 1 = (n + 1) + k by omega,
    Function.iterate_add_apply, hInv.iterate k x, hInv.iterate k y]

/-- The weight on a transported seed plaque is bounded by the global bound
on finitely many terms and the uniform geometric tail on the seed. -/
theorem exists_upper_backwardJacWeight_image_of_decay
    (e : X ≃ᵐ X) (φ : X → ℝ) {S : Set X} (k : ℕ)
    {L K ζ : ℝ} (hL : 0 ≤ L) (hζ : 0 < ζ)
    (hGlobal : ∀ x, |φ x| ≤ L)
    (hDecay : ∀ x ∈ S, ∀ y ∈ S, ∀ n : ℕ,
      |backwardLogJacTerm e.symm φ x y n| ≤ K * Real.exp (-ζ * n)) :
    ∃ B : ℝ≥0∞, B ≠ ∞ ∧ ∀ x ∈ ((⇑e)^[k]) '' S, ∀ y ∈ ((⇑e)^[k]) '' S,
      backwardJacWeight e.symm φ x y ≤ B := by
  let B := ENNReal.ofReal (Real.exp
    (max (K * Real.exp (ζ * k)) (2 * L * Real.exp (ζ * k)) / (1 - Real.exp (-ζ))))
  refine ⟨B, ENNReal.ofReal_ne_top, ?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  have hInv : LeftInverse (⇑e.symm) (⇑e) := e.symm_apply_apply
  have hTail (n : ℕ) :
      |backwardLogJacTerm e.symm φ ((⇑e)^[k] x) ((⇑e)^[k] y) (n + k)| ≤ K * Real.exp (-ζ * n) := by
    simpa only [backwardLogJacTerm, show n + k + 1 = (n + 1) + k by omega,
      Function.iterate_add_apply, hInv.iterate k x, hInv.iterate k y] using hDecay x hx y hy n
  have hTail' (n : ℕ) (hn : k ≤ n) :
      |backwardLogJacTerm e.symm φ ((⇑e)^[k] x) ((⇑e)^[k] y) n| ≤
        K * Real.exp (ζ * k) * Real.exp (-ζ * n) := by
    have hT := hTail (n - k)
    rw [Nat.sub_add_cancel hn] at hT
    refine hT.trans_eq ?_
    rw [mul_assoc, ← Real.exp_add, Nat.cast_sub hn]
    congr 2
    ring
  obtain ⟨_, _, hUp⟩ := backwardJacWeight_bounds_of_eventual_decay
    (g := ⇑e.symm) (φ := φ) ((⇑e)^[k] x) ((⇑e)^[k] y) hL hζ k
    (fun _ _ => ⟨hGlobal _, hGlobal _⟩) hTail'
  exact hUp

end RenormalisationCLT.Pesin.Maldonado.SRBDensityAux
