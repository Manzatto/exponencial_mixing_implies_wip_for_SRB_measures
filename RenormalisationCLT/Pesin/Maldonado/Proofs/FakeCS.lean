import RenormalisationCLT.Pesin.Maldonado.FakeCSData

/-!
# Proposition 4.1 (`fakecsconstruction`): box mass and pullback facts

The verified proposition is `exists_fakeCSFoliation` in `FakeCS.lean`. The results
here give mass bounds for finite unions and containment of the pullback
components. The file also retains the earlier statement for comparison.
-/

open Set Filter Topology Manifold MeasureTheory ProbabilityTheory Bundle Metric
open scoped ContDiff ENNReal

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado

variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {du ds : ℕ}
  {T : M ≃ₜ M} {μ : Measure M} {lam δ : ℝ}

/-- For a good family, the boxes are disjoint and measurable, so the measure of the union of the
boxes indexed by a finset is the sum of their measures. -/
theorem measure_biUnion_box (C : LyapunovCharts T μ lam δ du ds) {τ ε D γ l r ξ : ℝ}
    {B : BoxFamily M du ds} (hB : IsGoodBoxFamily C τ ε D γ l r ξ B) (s : Finset (Fin B.N)) :
    μ (⋃ i ∈ s, B.box C ξ r i) = ∑ i ∈ s, μ (B.box C ξ r i) :=
  measure_biUnion_finset (fun _ _ _ _ hij => hB.disjoint hij) (fun i _ => hB.measurableSet_box i)

/-- `primesize` with the trivial choices `J'_n = J_n`, `I_n(j) = I_n`: for a good family of
accuracy `ε^{1000}`, `μ(⋃ C_i) > 1 - ε^k` for every `k ≤ 1000` (`0 < ε < 1`). -/
theorem primesize_univ (C : LyapunovCharts T μ lam δ du ds) {τ ε D γ l r ξ : ℝ}
    {B : BoxFamily M du ds} (hB : IsGoodBoxFamily C τ (ε ^ 1000) D γ l r ξ B)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) {k : ℕ} (hk : k ≤ 1000) :
    ENNReal.ofReal (1 - ε ^ k) < μ (⋃ i ∈ (Finset.univ : Finset (Fin B.N)), B.box C ξ r i) := by
  rw [measure_biUnion_box C hB]
  refine lt_of_le_of_lt (ENNReal.ofReal_le_ofReal ?_) hB.cover
  have : ε ^ 1000 ≤ ε ^ k := pow_le_pow_of_le_one hε0 hε1 hk
  linarith

/-- The pull-back set `C_j ∩ f^{-n}(⋃_{I} C̄_i)` is the union of its connected components; in
particular `Good j := pullbackSet` satisfies the saturation condition of (c1). -/
theorem connectedComponentIn_subset_pullbackSet (C : LyapunovCharts T μ lam δ du ds)
    (B Bb : BoxFamily M du ds) (ξ r ξb rb : ℝ) (n : ℕ) (j : Fin B.N) (Ij : Finset (Fin Bb.N))
    (x : M) : connectedComponentIn (B.pullbackSet C Bb ξ r ξb rb n j Ij) x ⊆
      B.pullbackSet C Bb ξ r ξb rb n j Ij :=
  connectedComponentIn_subset _ _

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M' : Type*} [MetricSpace M'] [ChartedSpace H M']
  [RiemannianBundle (fun (x : M') ↦ TangentSpace I x)]
  [MeasurableSpace M'] [BorelSpace M'] [CompactSpace M'] [ConnectedSpace M']
  [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M']
  [IsContMDiffRiemannianBundle I ∞ E (fun (x : M') ↦ TangentSpace I x)]
  [IsRiemannianManifold I M']

open BoxFamily in
/-- Earlier interface with the good-component estimates restricted to selected
boxes and the leaf exponent depending on the chart system. -/
def FakeCSFoliationStatement' {β : ℝ} (T : C1PlusHolderDiffeo I M' β) (μ : Measure M')
    (β₀ : ℝ) (lam : ℝ) : Prop :=
    ∃ ε₁ > 0, ∃ Kf : ℝ, ∀ ε ∈ Ioo 0 ε₁, ∀ (du ds : ℕ)
      (C : LyapunovCharts T.toHomeomorph μ lam (deltaOf ε) du ds), ∃ α₃ > 0, ∀ τ > 0, ∀ D > 0,
      ∃ A > 0, ∀ l r ξ lb rb ξb : ℕ → ℝ,
        FakeCSScales β₀ β (deltaOf ε) (du + ds) l r ξ lb rb ξb →
        ∃ n₀ : ℕ, ∀ n > n₀, ∀ B Bb : BoxFamily M' du ds,
          IsGoodBoxFamily C τ (ε ^ 1000) D β (l n) (r n) (ξ n) B →
          IsGoodBoxFamily C τ (ε ^ 1000) D β (lb n) (rb n) (ξb n) Bb →
          ∃ (J' : Finset (Fin B.N)) (Ij : Fin B.N → Finset (Fin Bb.N)) (Good : Fin B.N → Set M'),
            ENNReal.ofReal (1 - ε ^ 80) < μ (⋃ j ∈ J', B.box C (ξ n) (r n) j) ∧
            (∀ j, ENNReal.ofReal (1 - ε ^ 3) < μ (⋃ i ∈ Ij j, Bb.box C (ξb n) (rb n) i)) ∧
            ∀ j ∈ J', Good j ⊆ B.pullbackSet C Bb (ξ n) (r n) (ξb n) (rb n) n j (Ij j) ∧
              (∀ x ∈ Good j, connectedComponentIn
                (B.pullbackSet C Bb (ξ n) (r n) (ξb n) (rb n) n j (Ij j)) x ⊆ Good j) ∧
              ENNReal.ofReal (1 - ε ^ 2) * μ (B.box C (ξ n) (r n) j) ≤ μ (Good j) ∧
              (∀ x ∈ Good j, ∃ φ : Eu ds → Eu du, IsC1Hol α₃ (Kf * deltaOf ε) φ ∧
                (C.chart (B.z j)).symm ''
                    B.fakeCSLeaf C Bb (ξ n) (r n) (ξb n) (rb n) n j (Ij j) x ⊆
                  vGraph (B.c j) (r n) φ) ∧
              HolonomyJacBound (B.inChart C j
                  ((B.fakeCSLeaf C Bb (ξ n) (r n) (ξb n) (rb n) n j (Ij j)) '' Good j))
                β A ε (B.c j) (ξ n) (r n) ∧
              ∀ x ∈ Good j, ∀ y ∈ B.fakeCSLeaf C Bb (ξ n) (r n) (ξb n) (rb n) n j (Ij j) x,
                ∀ y' ∈ B.fakeCSLeaf C Bb (ξ n) (r n) (ξb n) (rb n) n j (Ij j) x, ∀ k ≤ n,
                  dist ((⇑T)^[k] y) ((⇑T)^[k] y') ≤
                    τ⁻¹ ^ 2 * Real.exp (2 * Real.sqrt (deltaOf ε) * k) * dist y y'

end RenormalisationCLT.Pesin.Maldonado
