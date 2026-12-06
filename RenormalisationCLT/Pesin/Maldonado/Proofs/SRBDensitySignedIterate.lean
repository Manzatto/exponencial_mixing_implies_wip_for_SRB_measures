import RenormalisationCLT.Pesin.Maldonado.Proofs.SRBDensityLocalLeafTopology
import RenormalisationCLT.Pesin.Maldonado.Proofs.SRBDensitySaturation
import Mathlib.Geometry.Manifold.Diffeomorph

/-! Enumerate all signed diffeomorphism iterates and transport plaque germs. -/

open Filter Function Manifold MeasureTheory Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado.SRBDensityAux

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [MeasurableSpace M] [BorelSpace M]

/-- The natural iterates, viewed as diffeomorphisms. -/
def diffeoIterate (T : M ≃ₘ^1⟮I, I⟯ M) : ℕ → M ≃ₘ^1⟮I, I⟯ M
  | 0 => Diffeomorph.refl I M 1
  | n + 1 => (diffeoIterate T n).trans T

@[simp]
theorem coe_diffeoIterate (T : M ≃ₘ^1⟮I, I⟯ M) (n : ℕ) :
    ⇑(diffeoIterate T n) = (⇑T)^[n] := by
  induction n with
  | zero => rfl
  | succ n ih => rw [diffeoIterate, Diffeomorph.coe_trans, ih, Function.iterate_succ']

@[simp]
theorem coe_symm_diffeoIterate (T : M ≃ₘ^1⟮I, I⟯ M) (n : ℕ) :
    ⇑(diffeoIterate T n).symm = (⇑T.symm)^[n] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change ((⇑(diffeoIterate T n).symm) ∘ ⇑T.symm) = _
    rw [ih, Function.iterate_succ]

/-- A countable enumeration of the forward and backward iterates. -/
def signedDiffeoIterate (T : M ≃ₘ^1⟮I, I⟯ M) (n : ℕ) : M ≃ₘ^1⟮I, I⟯ M :=
  if n.unpair.1 = 0 then diffeoIterate T n.unpair.2 else diffeoIterate T.symm n.unpair.2

theorem orbitHull_eq_iUnion_signedDiffeoIterate (T : M ≃ₘ^1⟮I, I⟯ M) (S : Set M) :
    orbitHull T.toHomeomorph.toMeasurableEquiv S = ⋃ n, (signedDiffeoIterate T n) '' S := by
  ext x
  constructor
  · rintro ⟨n, hx | hx⟩
    · refine mem_iUnion.mpr ⟨Nat.pair 1 n, (⇑T)^[n] x, hx, ?_⟩
      rw [signedDiffeoIterate, Nat.unpair_pair, ite_eq_right (by norm_num : (1 : ℕ) ≠ 0)]
      change (diffeoIterate T.symm n) ((⇑T)^[n] x) = x
      rw [coe_diffeoIterate]
      have hInv : LeftInverse (⇑T.symm) (⇑T) := T.symm_apply_apply
      exact hInv.iterate n x
    · refine mem_iUnion.mpr ⟨Nat.pair 0 n, (⇑T.symm)^[n] x, hx, ?_⟩
      rw [signedDiffeoIterate, Nat.unpair_pair, ite_eq_left rfl]
      change (diffeoIterate T n) ((⇑T.symm)^[n] x) = x
      rw [coe_diffeoIterate]
      have hInv : LeftInverse (⇑T) (⇑T.symm) := T.apply_symm_apply
      exact hInv.iterate n x
  · rintro hx
    obtain ⟨n, y, hy, rfl⟩ := mem_iUnion.mp hx
    refine ⟨n.unpair.2, ?_⟩
    by_cases hn : n.unpair.1 = 0
    · right
      change (⇑T.symm)^[n.unpair.2] ((signedDiffeoIterate T n) y) ∈ S
      have hInv : LeftInverse (⇑T.symm) (⇑T) := T.symm_apply_apply
      rwa [signedDiffeoIterate, ite_eq_left hn, coe_diffeoIterate, hInv.iterate _ y]
    · left
      change (⇑T)^[n.unpair.2] ((signedDiffeoIterate T n) y) ∈ S
      have hInv : LeftInverse (⇑T) (⇑T.symm) := T.apply_symm_apply
      rwa [signedDiffeoIterate, ite_eq_right hn, coe_diffeoIterate, hInv.iterate _ y]

/-- A signed time translation changes the coefficient of a locally uniform
backward bound and preserves its rate. -/
theorem exists_locallyUniform_backward_signedDiffeoIterate
    (T : M ≃ₘ^1⟮I, I⟯ M) {V : Type*} {f : V → M} {u : V} {U : Set V} {K q : ℝ}
    (h : ∀ᶠ k : ℕ in atTop, ∀ v ∈ U,
      dist ((⇑T.toHomeomorph.symm)^[k] (f v)) ((⇑T.toHomeomorph.symm)^[k] (f u)) ≤
        K * Real.exp (-(q * k))) (n : ℕ) :
    (∃ K' : ℝ, ∀ᶠ k : ℕ in atTop, ∀ v ∈ U,
      dist ((⇑T.toHomeomorph.symm)^[k] ((signedDiffeoIterate T n) (f v)))
        ((⇑T.toHomeomorph.symm)^[k] ((signedDiffeoIterate T n) (f u))) ≤
          K' * Real.exp (-(q * k))) ∧
    (∃ K' : ℝ, ∀ᶠ k : ℕ in atTop, ∀ v ∈ U,
      dist ((⇑T.toHomeomorph.symm)^[k] ((signedDiffeoIterate T n).symm (f v)))
        ((⇑T.toHomeomorph.symm)^[k] ((signedDiffeoIterate T n).symm (f u))) ≤
          K' * Real.exp (-(q * k))) := by
  let j := n.unpair.2
  have hF := eventually_locally_uniform_backward_forward_iterate h j
  have hB := eventually_locally_uniform_backward_backward_iterate h j
  have hTwice : ⇑T.symm.symm = ⇑T := rfl
  by_cases hn : n.unpair.1 = 0
  · refine ⟨⟨K * Real.exp (q * j), ?_⟩, ⟨K * Real.exp (-(q * j)), ?_⟩⟩
    · simpa only [signedDiffeoIterate, ite_eq_left hn, coe_diffeoIterate, j,
        Diffeomorph.coe_toHomeomorph, Diffeomorph.coe_toHomeomorph_symm] using hF
    · simpa only [signedDiffeoIterate, ite_eq_left hn, coe_symm_diffeoIterate, j,
        Diffeomorph.coe_toHomeomorph_symm] using hB
  · refine ⟨⟨K * Real.exp (-(q * j)), ?_⟩, ⟨K * Real.exp (q * j), ?_⟩⟩
    · simpa only [signedDiffeoIterate, ite_eq_right hn, coe_diffeoIterate, j,
        Diffeomorph.coe_toHomeomorph_symm] using hB
    · simpa only [signedDiffeoIterate, ite_eq_right hn, coe_symm_diffeoIterate, hTwice, j,
        Diffeomorph.coe_toHomeomorph, Diffeomorph.coe_toHomeomorph_symm] using hF

end RenormalisationCLT.Pesin.Maldonado.SRBDensityAux
