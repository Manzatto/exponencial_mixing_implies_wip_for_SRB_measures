import RenormalisationCLT.Pesin.Maldonado.Proofs.ManifoldCharts
import RenormalisationCLT.Pesin.Maldonado.Proofs.UnstableAssembly
import RenormalisationCLT.Pesin.Unstable.PesinDiscs

/-! Pesin's unstable manifold theorem and uniform intrinsic disks on compact blocks. -/

open Set Filter Topology Manifold Metric MeasureTheory Bundle
open scoped ContDiff Manifold Topology ENNReal

noncomputable section

namespace RenormalisationCLT.Pesin

open Maldonado PesinCharts PesinUnstable

private theorem eventually_assembly_scales {lam : ℝ} (hlam : 0 < lam) :
    ∀ᶠ δ : ℝ in 𝓝 0, δ < lam / 16 ∧
      Real.exp δ + δ < Real.exp (lam / 8) ∧
      Real.exp (lam / 8 - (lam - δ)) + δ * Real.exp (-(lam / 8)) < 1 ∧
      Real.exp δ + 3 * δ < Real.exp (lam - δ) ∧
      Real.exp δ * (Real.exp δ + 2 * δ) < Real.exp (lam - δ) - δ ∧
      Real.exp (3 * lam / 4 - (lam - δ)) + δ * Real.exp (-(3 * lam / 4)) < 1 := by
  have hs : ContinuousAt (fun δ : ℝ => Real.exp δ + δ) 0 := by fun_prop
  have hu : ContinuousAt (fun δ : ℝ =>
      Real.exp (lam / 8 - (lam - δ)) + δ * Real.exp (-(lam / 8))) 0 := by fun_prop
  have hg : ContinuousAt (fun δ : ℝ => Real.exp δ + 3 * δ) 0 := by fun_prop
  have hb : ContinuousAt (fun δ : ℝ => Real.exp δ * (Real.exp δ + 2 * δ)) 0 := by fun_prop
  have ht : ContinuousAt (fun δ : ℝ => Real.exp (lam - δ)) 0 := by fun_prop
  have ht' : ContinuousAt (fun δ : ℝ => Real.exp (lam - δ) - δ) 0 := by fun_prop
  have hf : ContinuousAt (fun δ : ℝ =>
      Real.exp (3 * lam / 4 - (lam - δ)) + δ * Real.exp (-(3 * lam / 4))) 0 := by fun_prop
  have hNear : ∀ᶠ δ : ℝ in 𝓝 0, δ < lam / 16 :=
    Iio_mem_nhds (by positivity : (0 : ℝ) < lam / 16)
  exact hNear.and
    ((hs.eventually_lt_const (by simpa using Real.one_lt_exp_iff.mpr (show 0 < lam / 8 by positivity))).and
      ((hu.eventually_lt_const (by simp [Real.exp_lt_one_iff]; linarith)).and
        ((hg.eventually_lt ht (by simpa using Real.one_lt_exp_iff.mpr hlam)).and
          ((hb.eventually_lt ht' (by simpa using Real.one_lt_exp_iff.mpr hlam)).and
            (hf.eventually_lt_const (by simp [Real.exp_lt_one_iff]; linarith))))))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [ConnectedSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

/-- The zero-dimensional immersed leaf used outside the regular set. -/
def pointLeaf (x : M) (β : ℝ) : ImmersedLeaf I M β where
  dim := 0
  param := fun _ => x
  holder := by
    apply (isC1PlusHolder_iff_locHolderAt (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 0))) (J := I)).mpr
    refine ⟨contMDiff_const, fun a => ?_⟩
    have he : writtenInExtChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) I a (fun _ => x) =
        fun _ => extChartAt I x x := rfl
    rw [he]
    refine (PesinUnstable.Charts.LocHolderAt.const (0 : EuclideanSpace ℝ (Fin 0) →L[ℝ] E)
      (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) a a)).congr ?_
    exact Eventually.of_forall (fun b => (hasFDerivAt_const (c := extChartAt I x x) b).fderiv.symm)
  injective := fun _ _ _ => Subsingleton.elim _ _
  immersion := by
    intro a u v _
    exact @Subsingleton.elim (EuclideanSpace ℝ (Fin 0)) inferInstance u v

/-- **Theorem 4.4 (Pesin).** Global unstable leaves are injectively immersed
at the exponent of the diffeomorphism, and admit uniformly contracted
embedded intrinsic disks on a compact exhaustion in measure. -/
theorem pesin_unstable_with_path_lifts {β : ℝ} (T : C1PlusHolderDiffeo I M β) (μ : Measure M)
    [IsProbabilityMeasure μ] (hμ : MeasurePreserving T μ μ) (herg : Ergodic T μ) (lam : ℝ)
    (hlam : IsSmallestPositiveExponent I T μ lam) :
    ∃ L : M → ImmersedLeaf I M β, (∀ᵐ x ∂μ,
      IsUnstableLeaf I M T.toHomeomorph x (L x) ∧
        UniformUnstablePathLift I T.toHomeomorph x (lam / 4) (L x).param) ∧
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∃ (P : ℝ → Set M) (ξ C : ℝ → ℝ),
      (∀ τ ∈ Ioo 0 τ₀, IsCompact (P τ) ∧ 0 < ξ τ) ∧
      (∀ τ τ', 0 < τ' → τ' < τ → τ < τ₀ → P τ ⊆ P τ') ∧
      Tendsto (fun τ => μ (P τ)) (𝓝[>] 0) (𝓝 1) ∧
      (∀ τ ∈ Ioo 0 τ₀, ∀ x ∈ P τ,
        IsUnstableLeaf I M T.toHomeomorph x (L x) ∧ (L x).IsEmbeddedDisc (ξ τ)) ∧
      (∀ τ ∈ Ioo 0 τ₀, ∀ x ∈ P τ, ∀ y ∈ (L x).ball (ξ τ), ∀ i : ℕ,
        dist ((⇑T.toHomeomorph.symm)^[i] x) ((⇑T.toHomeomorph.symm)^[i] y) ≤
          C τ * Real.exp (-lam * i / 2)) := by
  classical
  obtain ⟨g, hg, hmetric⟩ := (inferInstance :
    IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)).exists_contMDiff
  let : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) := ⟨g, hg.continuous, hmetric⟩
  obtain ⟨du, ds, _, _, δ₀, hδ₀, hCharts⟩ :=
    exists_affineLyapunovCharts_of_smallestPositiveExponent T μ hμ herg lam hlam
  obtain ⟨δ₁, hδ₁, hSmall⟩ := Metric.eventually_nhds_iff_ball.mp (eventually_assembly_scales hlam.1)
  let a := min δ₀ δ₁
  have ha : 0 < a := lt_min hδ₀ hδ₁
  let δ (j : ℕ) : ℝ := a / ((j : ℝ) + 2)
  have hd (j : ℕ) : 0 < δ j := div_pos ha (by positivity)
  have hda (j : ℕ) : δ j < a := div_lt_self ha (by linarith [Nat.cast_nonneg (α := ℝ) j])
  have hdLim : Tendsto δ atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  choose C hC using fun j => hCharts (δ j) ⟨hd j, (hda j).trans_le (min_le_left _ _)⟩
  have hsmall := hSmall (δ 0) (by
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos (hd 0)]
    exact (hda 0).trans_le (min_le_right _ _))
  let d := δ 0
  let A := C 0
  let R (x : M) := unstableRadii A x 0 / 2
  let G (x : M) := ∀ j, x ∈ (C j).reg
  have hG : ∀ᵐ x ∂μ, G x :=
    ae_all_iff.mpr (fun j => ae_iff.mpr (C j).measure_reg_compl)
  have hLocal (x : M) (hx : G x) : ∃ L : ImmersedLeaf I M β,
      IsUnstableLeaf I M T.toHomeomorph x L ∧
      UniformUnstablePathLift I T.toHomeomorph x (lam / 4) L.param ∧
      (∀ u ∈ closedBall 0 (R x), A.rad x * ‖u‖ ≤ dist x (L.param u)) ∧
      ∀ u, ‖u‖ < 2 * R x → ∀ i : ℕ,
        dist ((⇑T.toHomeomorph.symm)^[i] x) ((⇑T.toHomeomorph.symm)^[i] (L.param u)) ≤
          (A.rad x)⁻¹ * ‖u‖ * Real.exp (-(lam / 2 * i)) := by
    obtain ⟨p, h0, hrange, hinj, hholder, himm, hLift, hLower, hExp⟩ :=
      exists_globalUnstable_of_affineCharts T A (hC 0).1 (hC 0).2.1 (hx 0) hlam.1 (hd 0).le
        hsmall.1 hsmall.2.1 hsmall.2.2.1 hsmall.2.2.2.1 hsmall.2.2.2.2.1 hsmall.2.2.2.2.2
        (fun y hy => globalUnstable_eventually_quarter_rate (I := I) hlam.1 δ hd hdLim C hx hy)
    exact ⟨⟨du, p, hholder, hinj, himm⟩, ⟨h0, hrange⟩, hLift, hLower,
      fun u hu i => hExp u (by simpa only [R, two_mul, add_halves] using hu) i⟩
  let L (x : M) := if hx : G x then (hLocal x hx).choose else pointLeaf x β
  have hL (x : M) (hx : G x) :
      IsUnstableLeaf I M T.toHomeomorph x (L x) ∧
      UniformUnstablePathLift I T.toHomeomorph x (lam / 4) (L x).param ∧
      (∀ u ∈ closedBall 0 (R x), A.rad x * ‖u‖ ≤ dist x ((L x).param u)) ∧
      ∀ u, ‖u‖ < 2 * R x → ∀ i : ℕ,
        dist ((⇑T.toHomeomorph.symm)^[i] x) ((⇑T.toHomeomorph.symm)^[i] ((L x).param u)) ≤
          (A.rad x)⁻¹ * ‖u‖ * Real.exp (-(lam / 2 * i)) := by
    have hEq : L x = (hLocal x hx).choose := dite_eq_left hx
    rw [hEq]
    exact (hLocal x hx).choose_spec
  refine ⟨L, hG.mono (fun x hx => ⟨(hL x hx).1, (hL x hx).2.1⟩), ?_⟩
  apply exists_compact_pesin_discs_of_radial A (hd 0).le (α := 1) one_pos le_rfl L hG
    (fun _ hx => hx 0)
  intro x hx
  obtain ⟨hU, _, hLower, hExp⟩ := hL x hx
  exact ⟨hU, by simpa only [one_mul] using hLower,
    by simpa only [one_mul, R, two_mul, add_halves] using hExp⟩

/-- **Theorem 4.4** (Pesin).  Let `μ` be an ergodic invariant probability of the `C^{1+β}`
diffeomorphism `T`, and let `lam > 0` be its smallest positive Lyapunov exponent.  Then there is
a family of leaves `L x` such that for `μ`-a.e. `x`, `W^u(x)` is the injectively immersed
`C^{1+β}` submanifold `L x`; and for `0 < τ < τ₀` there are compact sets `P τ` (the Pesin sets
`𝒫_τ`) and constants `ξ τ > 0`, `C τ` such that
* (i) `P τ ⊆ P τ'` for `τ' < τ`, and `μ (P τ) → 1` as `τ → 0`;
* (ii) for `x ∈ P τ`, `L x` is the unstable manifold of `x` and `W^u_{ξ τ}(x)` is an embedded
  `C^{1+β}` disc;
* (iii) for `x ∈ P τ`, `y ∈ W^u_{ξ τ}(x)` and `i ≥ 0`,
  `d(T^{-i}x, T^{-i}y) ≤ C τ e^{-lam i / 2}` (4.2). -/
theorem pesin_unstable {β : ℝ} (T : C1PlusHolderDiffeo I M β) (μ : Measure M)
    [IsProbabilityMeasure μ] (hμ : MeasurePreserving T μ μ) (herg : Ergodic T μ) (lam : ℝ)
    (hlam : IsSmallestPositiveExponent I T μ lam) :
    ∃ L : M → ImmersedLeaf I M β, (∀ᵐ x ∂μ, IsUnstableLeaf I M T.toHomeomorph x (L x)) ∧
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∃ (P : ℝ → Set M) (ξ C : ℝ → ℝ),
      (∀ τ ∈ Ioo 0 τ₀, IsCompact (P τ) ∧ 0 < ξ τ) ∧
      -- (i)
      (∀ τ τ', 0 < τ' → τ' < τ → τ < τ₀ → P τ ⊆ P τ') ∧
      Tendsto (fun τ => μ (P τ)) (𝓝[>] 0) (𝓝 1) ∧
      -- (ii)
      (∀ τ ∈ Ioo 0 τ₀, ∀ x ∈ P τ,
        IsUnstableLeaf I M T.toHomeomorph x (L x) ∧ (L x).IsEmbeddedDisc (ξ τ)) ∧
      -- (iii)
      (∀ τ ∈ Ioo 0 τ₀, ∀ x ∈ P τ, ∀ y ∈ (L x).ball (ξ τ), ∀ i : ℕ,
        dist ((⇑T.toHomeomorph.symm)^[i] x) ((⇑T.toHomeomorph.symm)^[i] y) ≤
          C τ * Real.exp (-lam * i / 2)) := by
  obtain ⟨L, hL, hBlocks⟩ := pesin_unstable_with_path_lifts T μ hμ herg lam hlam
  exact ⟨L, hL.mono (fun _ hx => hx.1), hBlocks⟩

end RenormalisationCLT.Pesin
