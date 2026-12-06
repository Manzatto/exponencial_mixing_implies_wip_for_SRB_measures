import RenormalisationCLT.Pesin.Maldonado.FakeCS
import RenormalisationCLT.Pesin.Maldonado.Lemma52Data
import RenormalisationCLT.Pesin.Maldonado.Proofs.Lemma51GoodBoxes
import RenormalisationCLT.Pesin.Maldonado.Lemma52Connected

/-!
# (d) Maldonado's Lemmas 5.1 (`MainLemma`) and 5.2 (`MainLemma2`), the latter in effective form

`UnstablePieces` is a measurable partition of a set `𝒦` into pieces of local unstable manifolds
with a Rokhlin disintegration `(ζ, μ_W)`.

`maldonado_lemma52_effective` is Theorem 4.6 of the paper (= Lemma 5.2 of the source) **plus**
Step 1 of the proof of Proposition 4.8: the sets `B_j` can be chosen with (B1) and the sharp
form of (B2), `d(T^k y, T^k y') ≤ C_B e^{-δ n}` (`C_B = 2τ⁻² + 1`).  Also: the pieces lie in a
prescribed conull measurable set `G`, and each piece is contained in a local unstable manifold
`W^u_{Λ ξ_{n'}}(z)` of a point of `𝒫_τ` ((U2), upper half, in chart form).
-/

open Set Filter Topology Manifold MeasureTheory ProbabilityTheory Bundle Metric
open scoped ContDiff ENNReal

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado

universe u

variable
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M' : Type u} [MetricSpace M'] [ChartedSpace H M']
  [RiemannianBundle (fun (x : M') ↦ TangentSpace I x)]
  [MeasurableSpace M'] [BorelSpace M'] [CompactSpace M'] [ConnectedSpace M']
  [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M']
  [IsContinuousRiemannianBundle E (fun (x : M') ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun (x : M') ↦ TangentSpace I x)]
  [IsRiemannianManifold I M']

/-- Lemma 5.1 for supplied good-box disintegrations, admissible chart
transitions, and the inverse scale comparison. The result includes the
measurable plaque labels, the exceptional-set bound, and (E1). -/
alias maldonado_lemma51 := exists_lemma51_for_goodBoxDisintegrations

/-- **Theorem 4.6 of the paper = Lemma 5.2 (`MainLemma2`) of the source, effective form.**
`μ` ergodic SRB, exponentially mixing for Lipschitz observables with rate `β₀`.  For `ε` small,
`δ = ε^{100^{100}}`, every sequence `ξ` with
`e^{-β₀ k/(4d+2)} ≪ ξ_k ≪ e^{-(δ+2√δ)k}` (`scales52`) and every conull measurable `G`, there are
Lyapunov charts at precision `δ`, `τ > 0`, `Λ`, `C_B ≥ 0` and `n₀` such that for `n > n₀` the
data of `Lemma52Data` exist with `𝒦_n ⊆ G`: (U1), (U2) (pieces `⊆ W^u_{Λ ξ_{n'}}(z)`,
`z ∈ 𝒫_τ`), (B1) and the sharp (B2) `d(T^k y, T^k y') ≤ C_B e^{-δ n}`, `0 ≤ k ≤ n`. -/
theorem maldonado_lemma52_effective {β : ℝ} (T : C1PlusHolderDiffeo I M' β) (μ : Measure M')
    [IsProbabilityMeasure μ] (hμ : MeasurePreserving T μ μ) (herg : Ergodic T μ)
    (hSRB : IsSRB I β T.toHomeomorph μ) (β₀ C₀ : ℝ) (hβ₀ : 0 < β₀)
    (hEM : EMBound 1 T μ C₀ β₀) (lam : ℝ) (hlam : IsSmallestPositiveExponent I T μ lam) :
    ∃ ε₁ > 0, ∀ ε ∈ Ioo 0 ε₁, ∀ ξ : ℕ → ℝ, (∀ k, 0 < ξ k) →
      SmallO (fun k => Real.exp (-(β₀ / (4 * Module.finrank ℝ E + 2) * k))) ξ →
      SmallO ξ (fun k => Real.exp (-((deltaOf ε + 2 * Real.sqrt (deltaOf ε)) * k))) →
      ∀ G : Set M', MeasurableSet G → μ Gᶜ = 0 →
      ∃ (du ds : ℕ) (C : LyapunovCharts T.toHomeomorph μ lam (deltaOf ε) du ds),
        HasAffineCharts (I := I) C ∧ HasCoherentAffineCharts (I := I) C ∧
        ∃ (τ Λ CB : ℝ), 0 < τ ∧ 0 ≤ CB ∧ ∃ n₀ : ℕ, ∀ n > n₀,
        ∃ Dn : Lemma52Data C τ ε Λ CB ξ n, Dn.K ⊆ G := by
  exact maldonado_lemma52_effective_of_density T μ hμ herg β₀ C₀ hβ₀ hEM lam hlam
    (exists_srb_indexedPlaqueDensity T μ hμ herg hSRB lam hlam)

end RenormalisationCLT.Pesin.Maldonado
