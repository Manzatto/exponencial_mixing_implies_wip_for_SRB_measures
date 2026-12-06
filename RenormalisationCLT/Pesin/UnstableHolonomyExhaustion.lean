import RenormalisationCLT.Pesin.Unstable.PesinTheorem
import RenormalisationCLT.Manifold.Connected

/-! The a.e. local unstable contraction needed in the global holonomy partition. -/

open Set Filter Topology Metric MeasureTheory Manifold Bundle
open scoped ENNReal ContDiff Manifold

noncomputable section

namespace RenormalisationCLT.Pesin

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]

/-- The compact exhaustion in Pesin's theorem supplies an exponentially
contracted intrinsic neighborhood at almost every point. -/
theorem exists_ae_contracted_intrinsic_unstable_neighborhood_with_path_lifts {β : ℝ}
    (T : C1PlusHolderDiffeo I M β) (μ : Measure M)
    [IsProbabilityMeasure μ] (hinv : MeasurePreserving T μ μ) (herg : Ergodic T μ)
    {lam : ℝ} (hlam : IsSmallestPositiveExponent I T μ lam) :
    ∃ L : M → ImmersedLeaf I M β, ∀ᵐ x ∂μ, IsUnstableLeaf I M T.toHomeomorph x (L x) ∧
      PesinUnstable.UniformUnstablePathLift I T.toHomeomorph x (lam / 4) (L x).param ∧
      ∃ K R : ℝ, 0 < R ∧ ∀ y ∈ (L x).ball R, ∀ n : ℕ,
        dist ((⇑T.toHomeomorph.symm)^[n] x) ((⇑T.toHomeomorph.symm)^[n] y) ≤
          K * Real.exp (-(lam / 2 * n)) := by
  let : Nonempty M := nonempty_of_isProbabilityMeasure μ
  let : PathConnectedSpace M := Manifold.pathConnectedSpace_of_riemannian_metric (I := I)
  obtain ⟨L, hL, τ₀, hτ₀, P, ξ, K, hSet, _, hMass, _, hContract⟩ :=
    pesin_unstable_with_path_lifts T μ hinv herg lam hlam
  let τ (n : ℕ) : ℝ := τ₀ / ((n : ℝ) + 2)
  have ht (n : ℕ) : τ n ∈ Ioo 0 τ₀ :=
    ⟨div_pos hτ₀ (by positivity), div_lt_self hτ₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩
  have ht0 : Tendsto τ atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have ht' : Tendsto τ atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht0, Eventually.of_forall (fun n => (ht n).1)⟩
  let S := ⋃ n : ℕ, P (τ n)
  have hS : MeasurableSet S := MeasurableSet.iUnion (fun n => (hSet _ (ht n)).1.isClosed.measurableSet)
  have hBound (n : ℕ) : μ (P (τ n)) ≤ μ S :=
    measure_mono (subset_iUnion (fun j : ℕ => P (τ j)) n)
  have hFull : μ S = 1 := le_antisymm
    ((measure_mono (subset_univ S)).trans_eq (measure_univ (μ := μ))) <|
    le_of_tendsto (hMass.comp ht') (Eventually.of_forall hBound)
  have hAE := (ae_mem_iff_measure_eq hS.nullMeasurableSet).mpr (hFull.trans (measure_univ (μ := μ)).symm)
  refine ⟨L, ?_⟩
  filter_upwards [hL, hAE] with x hx hIn
  obtain ⟨n, hn⟩ := mem_iUnion.mp hIn
  refine ⟨hx.1, hx.2, K (τ n), ξ (τ n), (hSet _ (ht n)).2, fun y hy i => ?_⟩
  have he : -lam * (i : ℝ) / 2 = -(lam / 2 * i) := by ring
  simpa only [he] using hContract _ (ht n) x hn y hy i

/-- Almost every unstable leaf has an intrinsically contracted neighborhood. -/
theorem exists_ae_contracted_intrinsic_unstable_neighborhood {β : ℝ}
    (T : C1PlusHolderDiffeo I M β) (μ : Measure M)
    [IsProbabilityMeasure μ] (hinv : MeasurePreserving T μ μ) (herg : Ergodic T μ)
    {lam : ℝ} (hlam : IsSmallestPositiveExponent I T μ lam) :
    ∃ L : M → ImmersedLeaf I M β, ∀ᵐ x ∂μ, IsUnstableLeaf I M T.toHomeomorph x (L x) ∧
      ∃ K R : ℝ, 0 < R ∧ ∀ y ∈ (L x).ball R, ∀ n : ℕ,
        dist ((⇑T.toHomeomorph.symm)^[n] x) ((⇑T.toHomeomorph.symm)^[n] y) ≤
          K * Real.exp (-(lam / 2 * n)) := by
  obtain ⟨L, hL⟩ := exists_ae_contracted_intrinsic_unstable_neighborhood_with_path_lifts T μ hinv herg hlam
  exact ⟨L, hL.mono (fun _ hx => ⟨hx.1, hx.2.2⟩)⟩

end RenormalisationCLT.Pesin
