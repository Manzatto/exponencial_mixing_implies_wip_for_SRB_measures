import RenormalisationCLT.Pesin.Maldonado.Proofs.HigherUnstableAssembly
import RenormalisationCLT.Pesin.RegularityReduction
import RenormalisationCLT.Pesin.Unstable.PesinTheorem

/-! Pesin's unstable manifold theorem at higher differentiability orders. -/

open Set Filter Topology Manifold MeasureTheory Bundle Metric
open scoped ContDiff Manifold Topology ENNReal

noncomputable section

namespace RenormalisationCLT.Pesin

open Maldonado PesinCore PesinUnstable

private theorem eventually_higher_assembly_scales {lam : ℝ} (hlam : 0 < lam) (k du ds : ℕ) :
    let B := 1 + 2 * bumpC1 (Coord du ds)
    ∀ᶠ δ : ℝ in 𝓝 0, δ < lam / 16 ∧ ((k : ℝ) + 1) * δ < 3 * lam / 4 ∧
      Real.exp δ + B * δ < Real.exp (lam / 8) ∧
      Real.exp (lam / 8 - (lam - δ)) + B * δ * Real.exp (-(lam / 8)) < 1 ∧
      Real.exp δ + 3 * (B * δ) < Real.exp (lam - δ) ∧
      Real.exp (3 * lam / 4 - (lam - δ)) + B * δ * Real.exp (-(3 * lam / 4)) < 1 := by
  let B := 1 + 2 * bumpC1 (Coord du ds)
  have hs : ContinuousAt (fun δ : ℝ => Real.exp δ + B * δ) 0 := by fun_prop
  have hu : ContinuousAt
      (fun δ : ℝ => Real.exp (lam / 8 - (lam - δ)) + B * δ * Real.exp (-(lam / 8))) 0 := by fun_prop
  have hg : ContinuousAt (fun δ : ℝ => Real.exp δ + 3 * (B * δ)) 0 := by fun_prop
  have ht : ContinuousAt (fun δ : ℝ => Real.exp (lam - δ)) 0 := by fun_prop
  have hf : ContinuousAt
      (fun δ : ℝ => Real.exp (3 * lam / 4 - (lam - δ)) + B * δ * Real.exp (-(3 * lam / 4))) 0 :=
    by fun_prop
  have hTemp : ContinuousAt (fun δ : ℝ => ((k : ℝ) + 1) * δ) 0 := by fun_prop
  have hδ : ∀ᶠ δ : ℝ in 𝓝 0, δ < lam / 16 := Iio_mem_nhds (by positivity)
  exact hδ.and
    ((hTemp.eventually_lt_const (by simpa using (show 0 < 3 * lam / 4 by positivity))).and
      ((hs.eventually_lt_const (by simpa using Real.one_lt_exp_iff.mpr (show 0 < lam / 8 by positivity))).and
        ((hu.eventually_lt_const (by simp [Real.exp_lt_one_iff]; linarith)).and
          ((hg.eventually_lt ht (by simpa using Real.one_lt_exp_iff.mpr hlam)).and
            (hf.eventually_lt_const (by simp [Real.exp_lt_one_iff]; linarith))))))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [ConnectedSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

variable (I) in
/-- Global unstable leaves with the specified regularity, compact nested
Pesin blocks, uniform embedded disks and their exponential contraction. -/
def HasPesinUnstableLeavesWith (T : M ≃ₜ M)
    (μ : Measure M) (lam β : ℝ) (regularity : ∀ d : ℕ, (Eu d → M) → Prop) : Prop :=
    ∃ L : M → ImmersedLeaf I M β, (∀ᵐ x ∂μ,
      IsUnstableLeaf I M T x (L x) ∧ regularity (L x).dim (L x).param) ∧
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∃ (P : ℝ → Set M) (ξ C : ℝ → ℝ),
      (∀ τ ∈ Ioo 0 τ₀, IsCompact (P τ) ∧ 0 < ξ τ) ∧
      (∀ τ τ', 0 < τ' → τ' < τ → τ < τ₀ → P τ ⊆ P τ') ∧
      Tendsto (fun τ => μ (P τ)) (𝓝[>] 0) (𝓝 1) ∧
      (∀ τ ∈ Ioo 0 τ₀, ∀ x ∈ P τ, IsUnstableLeaf I M T x (L x) ∧
        regularity (L x).dim (L x).param ∧ (L x).IsEmbeddedDisc (ξ τ)) ∧
      (∀ τ ∈ Ioo 0 τ₀, ∀ x ∈ P τ, ∀ y ∈ (L x).ball (ξ τ), ∀ i : ℕ,
        dist ((⇑T.symm)^[i] x) ((⇑T.symm)^[i] y) ≤
          C τ * Real.exp (-lam * i / 2))

set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Select a fast graph atlas and a family of slower comparison atlases
before assembling the local regularity estimates into compact blocks. -/
theorem pesin_unstable_with_higher_chart_assembly (k : ℕ)
    (T : C1PlusHolderDiffeo I M 1) (μ : Measure M) [IsProbabilityMeasure μ]
    (hμ : MeasurePreserving T μ μ) (herg : Ergodic T μ) (lam : ℝ)
    (hlam : IsSmallestPositiveExponent I T μ lam)
    (regularity : ∀ d : ℕ, (Eu d → M) → Prop)
    (hRegularity : ∀ d (p : Eu d → M), regularity d p → IsC1PlusHolder 𝓘(ℝ, Eu d) I 1 p)
    (hPoint : ∀ x : M, regularity 0 (fun _ => x))
    (hPrepare : ∀ {du ds : ℕ} {δ : ℝ} (A : LyapunovCharts T.toHomeomorph μ lam δ du ds),
      HasAffineCharts (I := I) A → HasCollaredAffineCharts (I := I) A →
      0 ≤ δ → δ < lam / 16 → ((k : ℝ) + 1) * δ < 3 * lam / 4 →
      (let B := 1 + 2 * bumpC1 (Coord du ds)
       Real.exp δ + B * δ < Real.exp (lam / 8) →
       Real.exp (lam / 8 - (lam - δ)) + B * δ * Real.exp (-(lam / 8)) < 1 →
       Real.exp δ + 3 * (B * δ) < Real.exp (lam - δ) →
       Real.exp (3 * lam / 4 - (lam - δ)) + B * δ * Real.exp (-(3 * lam / 4)) < 1 →
       ∃ α ∈ Ioo (0 : ℝ) (1 / 2), ∀ x ∈ A.reg,
         (∀ y ∈ Pesin.globalUnstable T.toHomeomorph x, ∀ᶠ n : ℕ in atTop,
           dist ((⇑T.toHomeomorph.symm)^[n] x) ((⇑T.toHomeomorph.symm)^[n] y) ≤ Real.exp (-(lam / 4 * n))) →
         ∃ p : Eu du → M, p 0 = x ∧ range p = Pesin.globalUnstable T.toHomeomorph x ∧
           Function.Injective p ∧ regularity du p ∧ (∀ u, Function.Injective (mfderiv 𝓘(ℝ, Eu du) I p u)) ∧
           (∀ u ∈ closedBall 0 (α * unstableRadii A x 0 / 2), A.rad x * ‖u‖ ≤ dist x (p u)) ∧
           ∀ u, ‖u‖ < α * unstableRadii A x 0 → ∀ i : ℕ,
             dist ((⇑T.toHomeomorph.symm)^[i] x) ((⇑T.toHomeomorph.symm)^[i] (p u)) ≤
               (A.rad x)⁻¹ * ‖u‖ * Real.exp (-(lam / 2 * i)))) :
    HasPesinUnstableLeavesWith I T.toHomeomorph μ lam 1 regularity := by
  classical
  obtain ⟨g, hg, hmetric⟩ := (inferInstance :
    IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)).exists_contMDiff
  let : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) := ⟨g, hg.continuous, hmetric⟩
  obtain ⟨du, ds, _, _, δ₀, hδ₀, hCharts⟩ :=
    exists_affineLyapunovCharts_of_smallestPositiveExponent_with_collars T μ hμ herg lam hlam
  obtain ⟨δ₁, hδ₁, hSmall⟩ := Metric.eventually_nhds_iff_ball.mp
    (eventually_higher_assembly_scales hlam.1 k du ds)
  let a := min δ₀ δ₁
  have ha : 0 < a := lt_min hδ₀ hδ₁
  let δ (j : ℕ) : ℝ := a / ((j : ℝ) + 2)
  have hd (j : ℕ) : 0 < δ j := div_pos ha (by positivity)
  have hda (j : ℕ) : δ j < a := div_lt_self ha (by linarith [Nat.cast_nonneg (α := ℝ) j])
  have hdLim : Tendsto δ atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  choose C hC using fun j => hCharts (δ j) ⟨hd j, (hda j).trans_le (min_le_left _ _)⟩
  obtain ⟨hdSmall, hTemp, hs, hu, hgap, hfast⟩ := hSmall (δ 0) (by
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos (hd 0)]
    exact (hda 0).trans_le (min_le_right _ _))
  let A := C 0
  obtain ⟨α, hα, hAssembly⟩ := hPrepare A (hC 0).1 (hC 0).2.2.2
    (hd 0).le hdSmall hTemp hs hu hgap hfast
  let G (x : M) := ∀ j, x ∈ (C j).reg
  have hG : ∀ᵐ x ∂μ, G x := ae_all_iff.mpr (fun j => ae_iff.mpr (C j).measure_reg_compl)
  have hLocal (x : M) (hx : G x) : ∃ L : ImmersedLeaf I M 1,
      IsUnstableLeaf I M T.toHomeomorph x L ∧ regularity L.dim L.param ∧
      (∀ u ∈ closedBall 0 (α * unstableRadii A x 0 / 2), A.rad x * ‖u‖ ≤ dist x (L.param u)) ∧
      ∀ u, ‖u‖ < α * unstableRadii A x 0 → ∀ i : ℕ,
        dist ((⇑T.toHomeomorph.symm)^[i] x) ((⇑T.toHomeomorph.symm)^[i] (L.param u)) ≤
          (A.rad x)⁻¹ * ‖u‖ * Real.exp (-(lam / 2 * i)) := by
    obtain ⟨p, h0, hrange, hinj, hDiff, himm, hLow, hExp⟩ := hAssembly x (hx 0)
      (fun y hy => globalUnstable_eventually_quarter_rate (I := I) hlam.1 δ hd hdLim C hx hy)
    let hHolder := hRegularity du p hDiff
    exact ⟨⟨du, p, hHolder, hinj, himm⟩, ⟨h0, hrange⟩, hDiff, hLow, hExp⟩
  let L (x : M) := if hx : G x then (hLocal x hx).choose else pointLeaf x 1
  have hL (x : M) (hx : G x) :
      IsUnstableLeaf I M T.toHomeomorph x (L x) ∧ regularity (L x).dim (L x).param ∧
      (∀ u ∈ closedBall 0 (α * unstableRadii A x 0 / 2), A.rad x * ‖u‖ ≤ dist x ((L x).param u)) ∧
      ∀ u, ‖u‖ < α * unstableRadii A x 0 → ∀ i : ℕ,
        dist ((⇑T.toHomeomorph.symm)^[i] x) ((⇑T.toHomeomorph.symm)^[i] ((L x).param u)) ≤
          (A.rad x)⁻¹ * ‖u‖ * Real.exp (-(lam / 2 * i)) := by
    rw [show L x = (hLocal x hx).choose from dite_eq_left hx]
    exact (hLocal x hx).choose_spec
  have hGlobal (x : M) : regularity (L x).dim (L x).param := by
    by_cases hx : G x
    · exact (hL x hx).2.1
    · rw [show L x = pointLeaf x 1 from dite_eq_right hx]
      exact hPoint x
  refine ⟨L, hG.mono (fun x hx => ⟨(hL x hx).1, hGlobal x⟩), ?_⟩
  obtain ⟨τ₀, hτ₀, P, ξ, K, hComp, hMono, hLim, hDisc, hDecay⟩ :=
    exists_compact_pesin_discs_of_radial A (hd 0).le hα.1 (hα.2.le.trans (by norm_num)) L hG
      (fun _ hx => hx 0) (fun x hx => ⟨(hL x hx).1, (hL x hx).2.2⟩)
  exact ⟨τ₀, hτ₀, P, ξ, K, hComp, hMono, hLim,
    fun τ hτ x hx => ⟨(hDisc τ hτ x hx).1, hGlobal x, (hDisc τ hτ x hx).2⟩, hDecay⟩

/-- **Theorem 5.4 at integer regularity `k ≥ 2`.** The global unstable
parametrizations and the intrinsic disks on the compact blocks have class `C^k`. -/
theorem pesin_unstable_of_contMDiffNat {k : ℕ} (hk : 2 ≤ k) (F : M ≃ₘ^k⟮I, I⟯ M)
    (μ : Measure M) [IsProbabilityMeasure μ] (hμ : MeasurePreserving F μ μ)
    (herg : Ergodic F μ) (lam : ℝ) (hlam : IsSmallestPositiveExponent I F μ lam) :
    ∃ L : M → ImmersedLeaf I M 1, (∀ᵐ x ∂μ,
      IsUnstableLeaf I M F.toHomeomorph x (L x) ∧ ContMDiff 𝓘(ℝ, Eu (L x).dim) I k (L x).param) ∧
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∃ (P : ℝ → Set M) (ξ C : ℝ → ℝ),
      (∀ τ ∈ Ioo 0 τ₀, IsCompact (P τ) ∧ 0 < ξ τ) ∧
      (∀ τ τ', 0 < τ' → τ' < τ → τ < τ₀ → P τ ⊆ P τ') ∧
      Tendsto (fun τ => μ (P τ)) (𝓝[>] 0) (𝓝 1) ∧
      (∀ τ ∈ Ioo 0 τ₀, ∀ x ∈ P τ, IsUnstableLeaf I M F.toHomeomorph x (L x) ∧
        ContMDiff 𝓘(ℝ, Eu (L x).dim) I k (L x).param ∧ (L x).IsEmbeddedDisc (ξ τ)) ∧
      (∀ τ ∈ Ioo 0 τ₀, ∀ x ∈ P τ, ∀ y ∈ (L x).ball (ξ τ), ∀ i : ℕ,
        dist ((⇑F.toHomeomorph.symm)^[i] x) ((⇑F.toHomeomorph.symm)^[i] y) ≤
          C τ * Real.exp (-lam * i / 2)) := by
  let F₂ : M ≃ₘ^2⟮I, I⟯ M := ⟨F.toEquiv, F.contMDiff.of_le (by exact_mod_cast hk),
    F.symm.contMDiff.of_le (by exact_mod_cast hk)⟩
  let T := C1PlusHolderDiffeo.ofContMDiffTwo F₂
  change HasPesinUnstableLeavesWith I T.toHomeomorph μ lam 1
    (fun d (p : Eu d → M) => ContMDiff 𝓘(ℝ, Eu d) I k p)
  apply pesin_unstable_with_higher_chart_assembly k T μ hμ herg lam hlam
    (fun d (p : Eu d → M) => ContMDiff 𝓘(ℝ, Eu d) I k p)
    (fun _ _ hp => isC1PlusHolder_one_of_contMDiff_two (hp.of_le (by exact_mod_cast hk)))
    (fun _ => contMDiff_const)
  intro du ds δ A hA hCollar hδ hdSmall hTemp
  dsimp only
  intro hs hu hgap hfast
  obtain ⟨α, hα, B, hB, hBounds⟩ := exists_higher_derivative_chart_remainder_bound
    (T := T.toDiffeomorph) F.contMDiff hδ A hCollar
  exact ⟨α, hα, fun x hx hRate => exists_globalUnstable_of_higherAffineCharts hk F A hA hα
    hB hBounds hx hlam.1 hδ hdSmall hTemp hs hu hgap hfast hRate⟩

end RenormalisationCLT.Pesin
