import RenormalisationCLT.Pesin.Charts.PesinSets

/-! Invariant measurable carriers for almost-everywhere properties. -/

open Set Filter MeasureTheory

namespace RenormalisationCLT.PesinCharts

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {T : X ≃ᵐ X}

/-- A property that holds almost everywhere admits a measurable invariant conull set
on which it holds everywhere. The property itself may be nonmeasurable. -/
theorem exists_invariant_conull_subset (hT : MeasurePreserving T μ μ)
    {p : X → Prop} (hp : ∀ᵐ x ∂μ, p x) :
    ∃ R : Set X, MeasurableSet R ∧ μ Rᶜ = 0 ∧
      (∀ x, T x ∈ R ↔ x ∈ R) ∧ ∀ x ∈ R, p x := by
  let S := (toMeasurable μ {x | ¬ p x})ᶜ
  have hS : MeasurableSet S := (measurableSet_toMeasurable _ _).compl
  have hSp (x : X) (hx : x ∈ S) : p x := by
    by_contra hc
    exact hx (subset_toMeasurable μ _ hc)
  have hSae : ∀ᵐ x ∂μ, x ∈ S := by
    rw [ae_iff]
    change μ ((toMeasurable μ {x | ¬ p x})ᶜ)ᶜ = 0
    rw [compl_compl, measure_toMeasurable]
    exact ae_iff.mp hp
  let f : Equiv.Perm X := T.toEquiv
  have hiter (n : ℤ) : MeasurePreserving (f ^ n : Equiv.Perm X) μ μ := by
    cases n with
    | ofNat n =>
      rw [Int.ofNat_eq_natCast, zpow_natCast, Equiv.Perm.coe_pow]
      exact hT.iterate n
    | negSucc n =>
      rw [show Int.negSucc n = -((n + 1 : ℕ) : ℤ) by omega,
        zpow_neg, zpow_natCast, ← inv_pow, Equiv.Perm.coe_pow]
      exact (hT.symm T).iterate (n + 1)
  let R := ⋂ n : ℤ, (f ^ n) ⁻¹' S
  refine ⟨R, MeasurableSet.iInter fun n => hS.preimage (hiter n).measurable, ?_, ?_, ?_⟩
  · apply (ae_iff (p := fun x => x ∈ R)).mp
    simp only [R, mem_iInter, mem_preimage, ae_all_iff]
    intro n
    exact (hiter n).quasiMeasurePreserving.ae hSae
  · intro x
    simp only [R, mem_iInter, mem_preimage]
    have hshift (n : ℤ) : (f ^ (n + 1)) x = (f ^ n) (T x) := by
      rw [zpow_add, zpow_one, Equiv.Perm.mul_apply]
      rfl
    constructor
    · intro h n
      have hn := h (n - 1)
      rwa [← hshift, sub_add_cancel] at hn
    · intro h n
      rw [← hshift]
      exact h (n + 1)
  · intro x hx
    apply hSp x
    have h0 := mem_iInter.mp hx (0 : ℤ)
    change (f ^ (0 : ℤ)) x ∈ S at h0
    simpa only [zpow_zero, Equiv.Perm.one_apply] using h0

end RenormalisationCLT.PesinCharts
