import RenormalisationCLT.Pesin.Maldonado.Basic

/-! The measurable partition and the finite family of sets used in Lemmas 5.1 and 5.2. -/

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado

universe u

variable {M : Type u} [MetricSpace M] [MeasurableSpace M] {du ds : ℕ}

/-- A measurable partition of `K` into pieces `piece w ⊆ W^u_ρ(center w)` (`center w ∈ 𝒫_τ`),
with quotient measure `ζ` and conditional probabilities `cond w` carried by `piece w`
(Rokhlin disintegration of `μ|_K`). -/
structure UnstablePieces {T : M ≃ₜ M} {μ : Measure M} {lam δ : ℝ}
    (C : LyapunovCharts T μ lam δ du ds) (τ ε ρ : ℝ) where
  Ξ : Type u
  mΞ : MeasurableSpace Ξ
  K : Set M
  measurableSet_K : MeasurableSet K
  /-- (U1) -/
  measure_K : ENNReal.ofReal (1 - ε) < μ K
  piece : Ξ → Set M
  piece_disjoint : Pairwise (Function.onFun Disjoint piece)
  piece_subset_K : ∀ w, piece w ⊆ K
  center : Ξ → M
  center_mem : ∀ w, center w ∈ C.pesinSet τ
  /-- (U2), upper half: a piece of local unstable manifold of size `≤ ρ` -/
  piece_subset : ∀ w, piece w ⊆ C.localUnstable (center w) ρ
  ζ : @Measure Ξ mΞ
  cond : @Kernel Ξ M mΞ _
  cond_isMarkov : @IsMarkovKernel Ξ M mΞ _ cond
  cond_piece : ∀ w, ∀ᵐ y ∂(cond w), y ∈ piece w
  disint : ∀ S, MeasurableSet S → μ (S ∩ K) = @lintegral Ξ mΞ ζ (fun w => cond w S)

/-- The output of the effective Lemma 5.2 at time `n` (with `n' = ⌊εn⌋`): pieces of size
`≤ Λ ξ_{n'}` and finitely many pairwise disjoint measurable sets `B j`, `j ∈ J`, with
(B1) and the sharp (B2). -/
structure Lemma52Data {T : M ≃ₜ M} {μ : Measure M} {lam δ : ℝ}
    (C : LyapunovCharts T μ lam δ du ds) (τ ε Λ CB : ℝ) (ξ : ℕ → ℝ) (n : ℕ) extends
    UnstablePieces C τ ε (Λ * ξ ⌊ε * n⌋₊) where
  J : Finset ℕ
  B : ℕ → Set M
  measurableSet_B : ∀ j, MeasurableSet (B j)
  B_disjoint : (J : Set ℕ).PairwiseDisjoint B
  J' : Ξ → Finset ℕ
  J'_subset : ∀ w, J' w ⊆ J
  /-- (B1), covering -/
  cover : ∀ w, ENNReal.ofReal (1 - ε) < μ (⋃ j ∈ J' w, B j)
  /-- (B1), `μ(B_j)/(1+ε) ≤ μ_W(T^{-n'} B_j)` -/
  equi_lower : ∀ w, ∀ j ∈ J' w,
    μ (B j) ≤ ENNReal.ofReal (1 + ε) * cond w ((⇑T)^[⌊ε * n⌋₊] ⁻¹' B j)
  /-- (B1), `μ_W(T^{-n'} B_j) ≤ (1+ε) μ(B_j)` -/
  equi_upper : ∀ w, ∀ j ∈ J' w,
    cond w ((⇑T)^[⌊ε * n⌋₊] ⁻¹' B j) ≤ ENNReal.ofReal (1 + ε) * μ (B j)
  /-- sharp (B2), equation (4.8) of the paper -/
  sharp : ∀ j ∈ J, ∀ y ∈ B j, ∀ y' ∈ B j, ∀ k ≤ n,
    dist ((⇑T)^[k] y) ((⇑T)^[k] y') ≤ CB * Real.exp (-(δ * n))

end RenormalisationCLT.Pesin.Maldonado
