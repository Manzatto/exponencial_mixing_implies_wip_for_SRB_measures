import RenormalisationCLT.Pesin.Maldonado.Preliminaries
import RenormalisationCLT.Pesin.Maldonado.Proofs.SRBDensityPrerequisites

import RenormalisationCLT.Pesin.Maldonado.Proofs.SRBDensitySeedReference
import RenormalisationCLT.Pesin.Maldonado.Proofs.SRBDensityFinalize
import RenormalisationCLT.Pesin.Maldonado.Proofs.SRBDensityJuHol
import RenormalisationCLT.Pesin.Maldonado.Proofs.SRBDensityPlaqueContraction
import RenormalisationCLT.Pesin.Maldonado.Proofs.SRBDensityBundleBorel

/-!
# Comparing SRB conditionals with plaque volume

A positive good box supplies a Borel seed of unstable plaques. Its orbit gives
an invariant conull region and a measurable representative of the geometric
log Jacobian. The increasing partition and its forward exhaustion identify the
conditional measures on the indexed plaques there. Backward distortion gives
a uniform comparison with normalized leaf volume on sufficiently small plaques.
-/

open Set Filter Topology Manifold MeasureTheory ProbabilityTheory Bundle Metric
open scoped ContDiff ENNReal

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado

universe v

open SRBDensityAux

variable
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun (x : M) ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [ConnectedSpace M]
  [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun (x : M) ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

set_option maxHeartbeats 3000000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- The Ledrappier–Young density formula on a measurable plaque
disintegration in genuine Lyapunov charts.

The geometric construction provides a Borel, invariant union of global
unstable leaves of full `μ`-measure and a measurable log unstable Jacobian
`φ` there. Almost every plaque for the quotient measure lies in this union.
On each such plaque the backward log-Jacobian differences decay at a uniform
exponential rate, and the conditional density has the pairwise multiplicative formula
`ρ(y) = (∏_{n ≥ 1} Jᵘ(T^{-n} z) / Jᵘ(T^{-n} y)) * ρ(z)`. The constants are
uniform at a fixed Pesin scale, independently of the plaque disintegration. -/
theorem srb_ledrappierYoung_reference {β : ℝ} (T : C1PlusHolderDiffeo I M β) (μ : Measure M)
    [IsProbabilityMeasure μ] (hμ : MeasurePreserving T μ μ) (herg : Ergodic T μ)
    (hSRB : IsSRB I β T.toHomeomorph μ) (lam : ℝ) (hlam : IsSmallestPositiveExponent I T μ lam) :
    ∃ δ₁ > 0, ∀ δ ∈ Ioo 0 δ₁, ∀ (du ds : ℕ) (C : LyapunovCharts T.toHomeomorph μ lam δ du ds),
      HasAffineCharts (I := I) C → HasFullHolderCharts C.toLocalLyapunovCharts β →
      HasCoherentAffineCharts (I := I) C → HasCollaredAffineCharts (I := I) C → 0 < du →
      ∃ (φ : M → ℝ) (Z : Set M), Measurable φ ∧ MeasurableSet Z ∧ μ Zᶜ = 0 ∧
      (∀ x, T x ∈ Z ↔ x ∈ Z) ∧ (∀ x ∈ Z, globalUnstable T.toHomeomorph x ⊆ Z) ∧
      (∀ x ∈ C.reg, ∀ η : Eu du → Eu ds, ContDiff ℝ 1 η →
        C.chartUnstable x = {p | p.2 = η p.1} →
        ∀ a, (a, η a) ∈ ball 0 (C.rad x) → C.chart x (a, η a) ∈ Z →
          φ (C.chart x (a, η a)) =
            Real.log (plaqueTransportJacobian I I (fun u : Eu du => C.chart x (u, η u)) T a)) ∧
      ∃ τ₁ > 0, ∀ τ ∈ Ioo 0 τ₁, ∃ K α ζ : ℝ, 0 ≤ K ∧ 0 < α ∧ 0 < ζ ∧
      ∀ (Ξ : Type v) [MeasurableSpace Ξ] [StandardBorelSpace Ξ]
        (plaque : Ξ → Set M) (center : Ξ → M) (X : Set M)
        (ν : Measure Ξ) (idx : M → Ξ), Measurable idx → MeasurableSet X →
        (∀ w, center w ∈ C.pesinSet τ) →
        (∀ w, plaque w ⊆ C.localUnstable (center w) (C.rad (center w))) →
        (∀ w, ∀ y ∈ plaque w, ∃ ρ > 0,
          C.localUnstable (center w) (C.rad (center w)) ∩ ball y ρ ⊆ plaque w) →
        Pairwise (Function.onFun Disjoint plaque) →
        (∀ w, ∀ y ∈ plaque w, idx y = w) → (∀ w, plaque w ⊆ X) →
        (∀ x ∈ X, x ∈ plaque (idx x)) →
        (∃ κ : Kernel Ξ M, IsMarkovKernel κ ∧ (∀ w, ∀ᵐ y ∂(κ w), y ∈ plaque w) ∧
          ∀ S, MeasurableSet S → μ (S ∩ X) = ∫⁻ w, κ w S ∂ν) →
        ∃ κ₀ : Kernel Ξ M, IsMarkovKernel κ₀ ∧ (∀ w, ∀ᵐ y ∂(κ₀ w), y ∈ plaque w) ∧
          (∀ S, MeasurableSet S → μ (S ∩ X) = ∫⁻ w, κ₀ w S ∂ν) ∧
          ∀ᵐ w ∂ν, plaque w ⊆ Z ∧
            (∀ y ∈ plaque w, ∀ y' ∈ plaque w, ∀ n : ℕ,
              |φ ((⇑T.toHomeomorph.symm)^[n + 1] y) - φ ((⇑T.toHomeomorph.symm)^[n + 1] y')| ≤
                K * Real.exp (-ζ * n) * dist y y' ^ α) ∧
            NullMeasurableSet (plaque w) μH[(du : ℝ)] ∧ ∃ ρ : M → ℝ≥0∞,
            κ₀ w = (μH[(du : ℝ)].restrict (plaque w)).withDensity ρ ∧
            ∀ y ∈ plaque w, ∀ z ∈ plaque w, ρ y = ENNReal.ofReal (Real.exp (∑' n : ℕ,
              (φ ((⇑T.toHomeomorph.symm)^[n + 1] z) - φ ((⇑T.toHomeomorph.symm)^[n + 1] y)))) *
                ρ z := by
  classical
  let : Nonempty M := nonempty_of_isProbabilityMeasure μ
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  let : SecondCountableTopology (TangentBundle I M) := secondCountableTopology_tangentBundle (I := I)
  let : MeasurableSpace (TangentBundle I M) := borel (TangentBundle I M)
  let : BorelSpace (TangentBundle I M) := ⟨rfl⟩
  obtain ⟨gM, hgM, hMetric⟩ := (inferInstance :
    IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)).exists_contMDiff
  let : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    ⟨gM, hgM.continuous, hMetric⟩
  let : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    ⟨gM, hgM.of_le (by simp), hMetric⟩
  have hlam₀ : 0 < lam := hlam.1
  obtain ⟨δa, hδa, hA2⟩ := unstable_manifold_theorem_proof (M := M) lam hlam₀
  obtain ⟨δb, hδb, hContraction⟩ := unstable_plaque_backward_dynamics_with_rates (M := M) lam hlam₀
  obtain ⟨δs, hδs, hSeed⟩ := exists_positiveSRBSeed (I := I) (T := T.toDiffeomorph) (μ := μ) hlam₀
  obtain ⟨δj, hδj, hJuHol⟩ := exists_backwardLogJac_holder_on_pesinSets
    (I := I) (T := T.toDiffeomorph) (μ := μ) (β := β) hlam₀ T.β_pos T.β_le_one
  have hScales : ∀ᶠ d : ℝ in 𝓝 0,
      d < lam / 16 ∧ Real.sqrt d + d < lam / 8 ∧
      Real.exp d + d < Real.exp (lam / 8) ∧
      Real.exp (lam / 8 - (lam - d)) + d * Real.exp (-(lam / 8)) < 1 ∧
      Real.exp d + 3 * d < Real.exp (lam - d) ∧
      Real.exp d * (Real.exp d + 2 * d) < Real.exp (lam - d) - d ∧
      Real.exp (3 * lam / 4 - (lam - d)) + d * Real.exp (-(3 * lam / 4)) < 1 := by
    have hg : ContinuousAt (fun d : ℝ => Real.sqrt d + d) 0 := by fun_prop
    have hs : ContinuousAt (fun d : ℝ => Real.exp d + d) 0 := by fun_prop
    have hu : ContinuousAt (fun d : ℝ =>
        Real.exp (lam / 8 - (lam - d)) + d * Real.exp (-(lam / 8))) 0 := by fun_prop
    have h₁ : ContinuousAt (fun d : ℝ => Real.exp d + 3 * d) 0 := by fun_prop
    have h₂ : ContinuousAt (fun d : ℝ => Real.exp (lam - d)) 0 := by fun_prop
    have h₃ : ContinuousAt (fun d : ℝ => Real.exp d * (Real.exp d + 2 * d)) 0 := by fun_prop
    have h₄ : ContinuousAt (fun d : ℝ => Real.exp (lam - d) - d) 0 := by fun_prop
    have hf : ContinuousAt (fun d : ℝ =>
        Real.exp (3 * lam / 4 - (lam - d)) + d * Real.exp (-(3 * lam / 4))) 0 := by fun_prop
    have hnear : ∀ᶠ d : ℝ in 𝓝 0, d < lam / 16 := Iio_mem_nhds (by positivity)
    exact hnear.and ((hg.eventually_lt_const (by simpa using (show 0 < lam / 8 by positivity))).and
      ((hs.eventually_lt_const (by simpa using Real.one_lt_exp_iff.mpr (show 0 < lam / 8 by positivity))).and
        ((hu.eventually_lt_const (by simp [Real.exp_lt_one_iff]; linarith)).and
          ((h₁.eventually_lt h₂ (by simpa using Real.one_lt_exp_iff.mpr hlam₀)).and
            ((h₃.eventually_lt h₄ (by simpa using Real.one_lt_exp_iff.mpr hlam₀)).and
              (hf.eventually_lt_const (by simp [Real.exp_lt_one_iff]; linarith)))))))
  obtain ⟨δc, hδc, hnum⟩ := Metric.mem_nhds_iff.mp hScales
  refine ⟨min δa (min δb (min δs (min δj δc))),
    lt_min hδa (lt_min hδb (lt_min hδs (lt_min hδj hδc))), ?_⟩
  intro δ hδ du ds C hAffine hFull hCoherent hCollar hdu
  have ha : δ ∈ Ioo 0 δa := ⟨hδ.1, hδ.2.trans_le (min_le_left _ _)⟩
  have hb : δ ∈ Ioo 0 δb := ⟨hδ.1, hδ.2.trans_le
    ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hs : δ ∈ Ioo 0 δs := ⟨hδ.1, hδ.2.trans_le
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))⟩
  have hj : δ ∈ Ioo 0 δj := ⟨hδ.1, hδ.2.trans_le
    ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))⟩
  have hc : δ ∈ ball (0 : ℝ) δc := by
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδ.1]
    exact hδ.2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _))))
  obtain ⟨hδsmall, hSqrt, hStable, hUnstable, hGap₀, hBunch, hFast⟩ := hnum hc
  let γ := 5 * lam / 8
  let κ := lam - Real.sqrt δ - δ
  have hGap : 4 * δ < γ := by dsimp [γ]; linarith
  have hRate : lam / 2 ≤ γ - 2 * δ := by dsimp [γ]; linarith
  have hSqrtNonneg := Real.sqrt_nonneg δ
  have hκ : γ - δ < κ := by dsimp [γ, κ]; linarith [hδ.1]
  obtain ⟨_, _, _, hGraphs⟩ := hA2 δ ha T.toHomeomorph μ du ds C
  have hBack (x : M) (hx : x ∈ C.reg) (p : Coord du ds) (hp : p ∈ C.chartUnstable x)
      (q : Coord du ds) (hq : q ∈ C.chartUnstable x) (n : ℕ) :
      ‖C.bwd x n p - C.bwd x n q‖ ≤ Real.exp (-γ * n) * ‖p - q‖ := by
    obtain ⟨_, _, _, _, _, _, h⟩ := hGraphs x hx
    exact (h p hp q hq n).trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        (by dsimp [γ]; linarith [hδ.1]) (Nat.cast_nonneg n))) (norm_nonneg _))
  have hPar (x : M) (hx : x ∈ C.reg) : ∃ η : Eu du → Eu ds,
      ContDiff ℝ 1 η ∧ LipschitzWith 1 η ∧ ∀ p, p ∈ C.chartUnstable x ↔ p.2 = η p.1 := by
    obtain ⟨η, hEq, _, _, hLip, hη, _⟩ := hGraphs x hx
    exact ⟨η, hη.1, hLip, fun p => by simp only [hEq, mem_ofPred_eq]⟩
  have hNorm (x : M) (hx : x ∈ C.reg) (p : Coord du ds) (hp : p ∈ C.chartUnstable x) :
      ‖p‖ = ‖p.1‖ := by
    obtain ⟨η, hEq, h₀, _, hLip, _⟩ := hGraphs x hx
    have hpη : p.2 = η p.1 := by simpa only [hEq, mem_ofPred_eq] using hp
    rw [ChartA.norm_coord, max_eq_left]
    rw [hpη]
    simpa [h₀] using hLip.dist_le_mul p.1 0
  have hContraction' := (hContraction δ hb).2 T.toHomeomorph μ du ds C
  have hPair (x : M) (hx : x ∈ C.reg) := (hContraction' x hx).1
  have hMap (x : M) (hx : x ∈ C.reg) (q : ℝ) (hq : q ≤ C.rad x) (n : ℕ) :
      (⇑T.toHomeomorph.symm)^[n] '' C.localUnstable x q ⊆
        C.localUnstable ((⇑T.toHomeomorph.symm)^[n] x) (Real.exp (-κ * n) * q) := by
    intro y hy
    obtain ⟨p, hp, he⟩ := (hContraction' x hx).2 q hq n hy
    have hqpos : 0 < q := pos_of_mul_pos_right
      ((norm_nonneg p.1).trans_lt hp.2) (Real.exp_pos _).le
    have hExp : Real.exp (-(lam - Real.sqrt δ) * n) ≤ Real.exp (-κ * n) := by
      apply Real.exp_le_exp.mpr
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg n)
      dsimp [κ]
      linarith [hδ.1]
    exact ⟨p, ⟨hp.1, hp.2.trans_le (mul_le_mul_of_nonneg_right hExp hqpos.le)⟩, he⟩
  obtain ⟨S, _, _⟩ := hSeed δ hs du ds C hCoherent hdu (g₀ := γ) (by linarith) hRate hBack
    1 one_pos 1 one_pos
  have hAssemble := ae_exists_assembled_unstable_locallyUniform T μ hμ herg hlam C hAffine hFull
    hδ.1.le hδsmall hStable hUnstable hGap₀ hBunch hFast
  have hAssemble' : ∀ᵐ x ∂μ, ∃ L : ImmersedLeaf I M β, L.dim = du ∧
      IsUnstableLeaf I M T.toHomeomorph x L ∧
      ∀ u, ∃ U ∈ 𝓝 u, ∃ K q : ℝ, γ - δ < q ∧ ∀ᶠ n : ℕ in atTop, ∀ v ∈ U,
        dist ((⇑T.toHomeomorph.symm)^[n] (L.param v)) ((⇑T.toHomeomorph.symm)^[n] (L.param u)) ≤
          K * Real.exp (-(q * n)) := by
    filter_upwards [hAssemble] with x hx
    obtain ⟨L, hDim, hL, hLoc, _⟩ := hx
    refine ⟨L, hDim, hL, fun u => ?_⟩
    obtain ⟨U, hU, K, hK⟩ := hLoc u
    exact ⟨U, hU, K, 3 * lam / 4 - δ, by dsimp [γ]; linarith, hK⟩
  have hDecayRate : γ - δ ≤ 3 * lam / 4 - δ := by dsimp [γ]; linarith
  have hDecay : ∀ᵐ x ∂μ, ∀ y ∈ globalUnstable T.toHomeomorph x, ∃ D ≥ 0, ∀ᶠ n : ℕ in atTop,
      dist ((⇑T.toHomeomorph.symm)^[n] y) ((⇑T.toHomeomorph.symm)^[n] x) ≤
        D * Real.exp (-(γ - δ) * n) := by
    filter_upwards [hAssemble] with x hx
    obtain ⟨_, _, _, _, h⟩ := hx
    intro y hy
    obtain ⟨D, hD, hNear⟩ := h y hy
    refine ⟨D, hD, hNear.mono fun n hn => hn.trans (mul_le_mul_of_nonneg_left ?_ hD)⟩
    exact Real.exp_le_exp.mpr (by
      simpa only [neg_mul] using (neg_le_neg (mul_le_mul_of_nonneg_right
        hDecayRate (Nat.cast_nonneg n))))
  obtain ⟨φ, Z, P, hφ, hZ, hZnull, hZinv, hZsat, hRead, ⟨ζ, hζ, hHol⟩, hLocal, hExhaust, hFormula⟩ :=
    exists_referenceFormula_of_positiveSRBSeed C S herg hSRB hAffine hδ.1 hGap hRate
      hκ hBack hMap hPair hNorm hPar hAssemble' hDecay T.β_pos
      (hJuHol δ hj du ds C hAffine hFull hCollar)
  refine ⟨φ, Z, hφ, hZ, hZnull, hZinv, hZsat, hRead, 1, one_pos, ?_⟩
  intro τ hτ
  obtain ⟨K, hK, hBound⟩ := hHol τ hτ.1
  refine ⟨K, β, ζ, hK, T.β_pos, hζ, ?_⟩
  intro Ξ _ _ plaque center X ν idx hidx hX hCenter hSub hOpen _ hOwn hWX hCover hDis
  obtain ⟨η, hη, hSupp, hDis⟩ := hDis
  let : IsMarkovKernel η := hη
  have hDens := ae_plaque_density_of_dynamicReference C hAffine P hδ.1.le (by linarith)
    hRate hκ hBack hPair hPar hNorm hφ hZnull hZsat hK hζ T.β_pos hBound
    hLocal hExhaust hFormula plaque center idx hidx hX ν η hCenter hSub hOpen
    hOwn hWX hCover hSupp hDis
  refine ⟨η, hη, hSupp, hDis, ?_⟩
  filter_upwards [hDens] with w hw
  exact ⟨hw.1, fun y hy z hz n => hBound _ (hCenter w) y ⟨hSub w hy, hw.1 hy⟩
    z ⟨hSub w hz, hw.1 hz⟩ n, hw.2.1.nullMeasurableSet, hw.2.2⟩

/-- Lemma `SRBdensityHol`: conditionals on sufficiently small plaques of an SRB
disintegration are comparable to their normalized leaf volumes. -/
theorem srb_condMeasure_approx {β : ℝ} (T : C1PlusHolderDiffeo I M β) (μ : Measure M)
    [IsProbabilityMeasure μ] (hμ : MeasurePreserving T μ μ) (herg : Ergodic T μ)
    (hSRB : IsSRB I β T.toHomeomorph μ) (lam : ℝ) (hlam : IsSmallestPositiveExponent I T μ lam) :
    ∃ δ₁ > 0, ∀ δ ∈ Ioo 0 δ₁, ∀ (du ds : ℕ) (C : LyapunovCharts T.toHomeomorph μ lam δ du ds),
      HasAffineCharts (I := I) C → HasFullHolderCharts C.toLocalLyapunovCharts β →
      HasCoherentAffineCharts (I := I) C → HasCollaredAffineCharts (I := I) C → 0 < du →
      ∃ τ₁ > 0, ∀ τ ∈ Ioo 0 τ₁, ∀ ε > 0, ∃ ε₀ > 0,
      ∀ (Ξ : Type v) [MeasurableSpace Ξ] [StandardBorelSpace Ξ]
        (plaque : Ξ → Set M) (center : Ξ → M) (X : Set M)
        (ν : Measure Ξ) (κ : Kernel Ξ M), IsMarkovKernel κ → MeasurableSet X →
        (∀ w, center w ∈ C.pesinSet τ) →
        (∀ w, plaque w ⊆ C.localUnstable (center w) (C.rad (center w))) →
        (∀ w, ∀ y ∈ plaque w, ∃ ρ > 0,
          C.localUnstable (center w) (C.rad (center w)) ∩ ball y ρ ⊆ plaque w) →
        (∀ w, Metric.diam (plaque w) < ε₀) → Pairwise (Function.onFun Disjoint plaque) →
        (∀ w, ∀ᵐ y ∂(κ w), y ∈ plaque w) →
        (∀ S, MeasurableSet S → μ (S ∩ X) = ∫⁻ w, κ w S ∂ν) →
        ∀ (idx : M → Ξ), Measurable idx → (∀ w, ∀ y ∈ plaque w, idx y = w) → (∀ w, plaque w ⊆ X) →
        (∀ x ∈ X, x ∈ plaque (idx x)) →
        ∀ᵐ w ∂ν, ∀ A, MeasurableSet A →
          ApproxMul (1 + ε) (κ w A) (μH[(du : ℝ)] (A ∩ plaque w) / μH[(du : ℝ)] (plaque w)) := by
  obtain ⟨δ₁, hδ₁, H⟩ := srb_ledrappierYoung_reference.{v} T μ hμ herg hSRB lam hlam
  refine ⟨δ₁, hδ₁, fun δ hδ du ds C hAffine hFull hCoherent hCollared hdu => ?_⟩
  obtain ⟨φ, Z, _, _, _, _, _, _, τ₁, hτ₁, H2⟩ := H δ hδ du ds C hAffine hFull hCoherent hCollared hdu
  refine ⟨τ₁, hτ₁, fun τ hτ ε hε => ?_⟩
  obtain ⟨K, α, ζ, hK, hα, hζ, Hdens⟩ := H2 τ hτ
  set L₀ := Real.log (1 + ε) / 2 with hL₀
  have hL₀pos : 0 < L₀ := by
    have : 0 < Real.log (1 + ε) := Real.log_pos (by linarith)
    positivity
  set q := 1 - Real.exp (-ζ) with hq
  have hqpos : 0 < q := by
    have : Real.exp (-ζ) < 1 := by simpa using Real.exp_lt_exp.2 (show -ζ < 0 by linarith)
    linarith
  set b := L₀ * q / (K + 1) with hb
  have hbpos : 0 < b := by positivity
  refine ⟨b ^ (1 / α), Real.rpow_pos_of_pos hbpos _, ?_⟩
  intro Ξ _ _ plaque center X ν κ hκ hX hc hsub hopen hdiam hdisj hκW hdis idx hidx hidxW hWX hCover
  obtain ⟨κ₀, hκ₀, hκ₀W, hdis₀, hgood⟩ :=
    Hdens Ξ plaque center X ν idx hidx hX hc hsub hopen hdisj hidxW hWX hCover ⟨κ, hκ, hκW, hdis⟩
  have huniq : κ =ᵐ[ν] κ₀ :=
    kernel_ae_eq_of_plaque_disintegration μ X plaque idx hidx hidxW ν κ κ₀ hκW hκ₀W hdis hdis₀
  filter_upwards [huniq, hgood] with w hw ⟨_, hhol, hmeas, ρ, hκ₀w, hρ⟩ A hA
  rw [hw]
  -- the density ratio bound on the plaque
  set a := Real.exp L₀ with ha
  have hbound : ∀ y ∈ plaque w, ∀ z ∈ plaque w, ρ y ≤ ENNReal.ofReal a * ρ z := by
    intro y hy z hz
    rw [hρ y hy z hz]
    gcongr
    -- `∑ (φ(T^{-(n+1)} z) - φ(T^{-(n+1)} y)) ≤ L₀`
    have hdyz : dist z y < b ^ (1 / α) :=
      (dist_le_diam_of_mem (isCompact_univ.isBounded.subset (subset_univ _)) hz hy).trans_lt
        (hdiam w)
    have hD : dist z y ^ α ≤ b := by
      calc dist z y ^ α ≤ (b ^ (1 / α)) ^ α :=
            Real.rpow_le_rpow dist_nonneg hdyz.le hα.le
        _ = b := by
            rw [← Real.rpow_mul hbpos.le, one_div, inv_mul_cancel₀ hα.ne', Real.rpow_one]
    obtain ⟨_, _, hratio⟩ := backwardJacWeight_comparison
      (g := T.toHomeomorph.symm) (φ := φ) (x := z) (y := y) (K := K) (D := dist z y ^ α) hζ
      (fun n => hhol z hz y hy n)
    apply (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos L₀).le).1
    refine hratio.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
    rw [div_le_iff₀ hqpos]
    calc K * dist z y ^ α ≤ K * b := by gcongr
      _ = L₀ * q * (K / (K + 1)) := by rw [hb]; field_simp
      _ ≤ L₀ * q := by
          have : K / (K + 1) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
          have : 0 ≤ L₀ * q := by positivity
          nlinarith
  have := density_ratio_bounds μH[(du : ℝ)] (plaque w) hmeas (κ₀ w) ρ hκ₀w
    (Real.exp_pos _).le hbound hA
  have ha2 : a ^ 2 = 1 + ε := by
    rw [ha, ← Real.exp_nat_mul, hL₀]
    push_cast
    rw [mul_div_cancel₀ _ two_ne_zero, Real.exp_log (by linarith)]
  rw [ha2] at this
  exact this

end RenormalisationCLT.Pesin.Maldonado
