import RenormalisationCLT.Pesin.Maldonado.Proofs.UnstableHolonomyScales

/-! Uniform backward separation of the two model branches on a shrinking patch. -/

open Set MeasureTheory

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado

variable {M : Type*} [MetricSpace M] [MeasurableSpace M]
  {T : M ≃ₜ M} {μ : Measure M} {lam δ : ℝ} {du ds : ℕ}
  (C : LyapunovCharts T μ lam δ du ds)

/-- Backward time on a finite forward segment is forward time counted from
the other end. -/
theorem bwd_fwd_sub_of_le (x : M) {n i : ℕ} (hi : i ≤ n) (p : Coord du ds) :
    C.bwd ((⇑T)^[n] x) i (C.fwd x n p) = C.fwd x (n - i) p := by
  have hX : (⇑T)^[i] ((⇑T)^[n - i] x) = (⇑T)^[n] x := by
    rw [← Function.iterate_add_apply, Nat.add_sub_of_le hi]
  have hF : C.fwd ((⇑T)^[n - i] x) i (C.fwd x (n - i) p) = C.fwd x n p := by
    rw [← Function.comp_apply (f := C.fwd ((⇑T)^[n - i] x) i), ← C.fwd_add,
      Nat.sub_add_cancel hi]
  have h := C.bwd_fwd ((⇑T)^[n - i] x) i (C.fwd x (n - i) p)
  rwa [hX, hF] at h

/-- Comparing the model orbit with the central orbit at each level has
exponentially small error when the backward starting patch shrinks. -/
theorem norm_bwd_sub_le_of_transverse_patch
    {x : M} (hx : x ∈ C.reg) (hδ : 0 ≤ δ) (F : CSGraphFoliation du ds)
    (n : ℕ) (p p₀ : Coord du ds) (hp : p ∈ C.fakeLeaf x n F p₀)
    (hGraph : ∀ z ∈ C.reg, ∀ k ≤ n, ∀ w, ∃ g : Eu ds → Eu du,
      LipschitzWith 1 g ∧ C.fakeLeaf z k F w = {u | u.1 = g u.2})
    {a L : ℝ} (ha : 2 * δ ≤ a) (hL : 0 ≤ L)
    (hSmall : ‖p - p₀‖ ≤ L * Real.exp (-a * n)) :
    ∀ i ≤ n, ‖C.bwd ((⇑T)^[n] x) i (C.fwd x n p) -
        C.bwd ((⇑T)^[n] x) i (C.fwd x n p₀)‖ ≤ L * Real.exp (-a * i) := by
  intro i hi
  rw [bwd_fwd_sub_of_le C x hi, bwd_fwd_sub_of_le C x hi]
  have hPush := norm_fwd_sub_le_of_pullback_transversal C hx hδ F n p₀ p hp hGraph (n - i) (Nat.sub_le _ _)
  rw [norm_sub_rev (C.fwd x (n - i) p₀), norm_sub_rev p₀] at hPush
  exact hPush.trans ((mul_le_mul_of_nonneg_left hSmall (by positivity)).trans
    (exp_error_at_intermediate_time hδ ha hL hi))

/-- The finite separation of model orbits is summable whenever the two
central orbits approach exponentially and both model points are in their
respective shrinking patches. -/
theorem norm_sub_of_transverse_tubes
    {a σ L₁ L₂ D : ℝ} (ha : a ≤ σ) (hD : 0 ≤ D) {P Q P₀ Q₀ : ℕ → Coord du ds} {i : ℕ}
    (h₁ : ‖P i - P₀ i‖ ≤ L₁ * Real.exp (-a * i))
    (h₂ : ‖Q i - Q₀ i‖ ≤ L₂ * Real.exp (-a * i))
    (hM : ‖P₀ i - Q₀ i‖ ≤ D * Real.exp (-σ * i)) :
    ‖P i - Q i‖ ≤ (L₁ + L₂ + D) * Real.exp (-a * i) := by
  have hS : Real.exp (-σ * (i : ℝ)) ≤ Real.exp (-a * i) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg ha) (Nat.cast_nonneg _))
  have hM' := hM.trans (mul_le_mul_of_nonneg_left hS hD)
  have hLeft := norm_sub_le_norm_sub_add_norm_sub (P i) (P₀ i) (Q i)
  have hRight := norm_sub_le_norm_sub_add_norm_sub (P₀ i) (Q₀ i) (Q i)
  rw [norm_sub_rev (Q₀ i) (Q i)] at hRight
  linarith only [hLeft, hRight, h₁, h₂, hM',
    show (L₁ + L₂ + D) * Real.exp (-a * i) =
      L₁ * Real.exp (-a * i) + L₂ * Real.exp (-a * i) + D * Real.exp (-a * i) by ring]

end RenormalisationCLT.Pesin.Maldonado
