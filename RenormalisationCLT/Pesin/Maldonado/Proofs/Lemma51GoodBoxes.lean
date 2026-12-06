import RenormalisationCLT.Pesin.Maldonado.Proofs.FakeCSSelectedFoliation
import RenormalisationCLT.Pesin.Maldonado.Proofs.Lemma51Assembly

/-! Lemma 5.1 from supplied good-box disintegrations and admissible scales. -/

open Set Filter Topology MeasureTheory Manifold Bundle TopologicalSpace
open scoped ENNReal Topology

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado

open BoxFamily

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [MeasurableSpace M] [BorelSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
  [LocallyConnectedSpace M] [SeparableSpace M]

set_option maxRecDepth 8192 in
set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 1000000 in
include I in
/-- The supplied source boxes and terminal plaques yield the partition of
Lemma 5.1. The inverse comparison is the one used to fit the pullbacks of
terminal plaques in the source cores. -/
theorem exists_lemma51_for_goodBoxDisintegrations_with_labels (T : M ≃ₜ M) (μ : Measure M) [IsProbabilityMeasure μ]
    (hPres : MeasurePreserving T μ μ) (lam : ℝ) (hlam : 0 < lam) (K₀ : ℝ) (du ds : ℕ) :
    ∃ δ₀ > 0, ∃ Kjac > 0, ∀ δ ∈ Ioo 0 δ₀, ∀ C : LyapunovCharts T μ lam δ du ds,
      C.K ≤ K₀ → GoodBoxesMixing.ChartOpen C →
      UniformAffineChartTransitions C → UniformSmoothChartTransitions C →
      ∃ α > 0, ∀ τ > 0, ∀ e ∈ Ioo 0 (1 / 8 : ℝ), ∀ η > 0,
        Kjac * du * δ < Real.log (1 + η) / 2 →
        ∀ D > 0, ∀ (β₀ γ K : ℝ), 0 < γ → γ ≤ α → 0 ≤ K →
        ∀ C₀ : ℝ, EMBound 1 T μ C₀ β₀ →
        ∀ l r ξ lb rb ξb : ℕ → ℝ, FakeCSScales β₀ γ δ (du + ds) l r ξ lb rb ξb →
        SmallO (fun n => Real.exp (-(lam / 2 * n)) * ξb n) l →
        ∀ sourceData : ℕ → BoxFamily M du ds → Prop,
        (∀ᶠ n in atTop, ∃ B : BoxFamily M du ds,
          IsGoodBoxFamily C τ (e ^ 1000) D γ (l n) (r n) (ξ n) B ∧ sourceData n B ∧
          ∃ (P : PlaqueDisintegration C B (ξ n) (r n) (l n) τ) (A : ℝ),
            A ≤ 1 / 2 ∧ P8On P γ A η (e ^ 1000) (du + ds)) →
        ∀ ε > 0, ε ≤ 1 →
        (1 + e ^ 10) * (1 - e ^ 5)⁻¹ * (1 - e ^ 1000)⁻¹ * (1 + e ^ 1000) ≤ 1 + ε ^ 2 / 32 →
        1 - ε ^ 2 / 32 < (1 - e ^ 2 * (1 - e ^ 1000)⁻¹) / (1 + e ^ 1000) →
        3 * e ^ 1000 + (2 * e ^ 80) / (ε / 2) < ε →
        ∃ Λ > 0, ∃ N, ∀ n > N, ∀ Bb : BoxFamily M du ds,
          IsGoodBoxFamily C τ (e ^ 1000) D γ (lb n) (rb n) (ξb n) Bb →
          (∀ i, ∀ y ∈ Bb.goodCenters C (ξb n) (rb n) (lb n) τ i,
            ∃ g : Eu du → Eu ds, Differentiable ℝ g ∧
              (C.chart (Bb.z i)).symm '' Bb.plaqueOf C (ξb n) (rb n) τ i y = hGraph (Bb.c i) (ξb n) g ∧
              ∀ a ∈ chartCube (Bb.c i).1 (ξb n), ‖fderiv ℝ g a‖ ≤ K * (ξb n) ^ γ) →
          ∃ B : BoxFamily M du ds, IsGoodBoxFamily C τ (e ^ 1000) D γ (l n) (r n) (ξ n) B ∧ sourceData n B ∧
            ∃ Q : PlaqueDisintegration C B (ξ n) (r n) (l n) τ,
              ∀ H : Set M, MeasurableSet H → μ H < ENNReal.ofReal (e ^ 1000) →
              ∃ (P : UnstablePieces C τ ε (Λ * ξ n)) (q : P.K → P.Ξ) (lift : P.Ξ → Q.Ξ),
                @Measurable _ _ _ P.mΞ q ∧ (∀ w, P.piece w = Subtype.val '' (q ⁻¹' {w})) ∧
                (∀ w, P.piece w = B.plaqueOf C (ξ n) (r n) τ (Q.boxIndex (lift w)) (Q.ctr (lift w))) ∧
                (∀ w, P.cond w = Q.kernel (lift w)) ∧
                (∀ w, P.cond w H < ENNReal.ofReal ε) ∧
                ∀ w, ∃ Istar : Finset (Fin Bb.N),
                  ENNReal.ofReal (1 - ε) < μ (⋃ i ∈ Istar, Bb.box C (ξb n) (rb n) i) ∧
                  ∀ i ∈ Istar, ApproxMul (1 + ε)
                    (P.cond w ((⇑T)^[n] ⁻¹' Bb.box C (ξb n) (rb n) i)) (μ (Bb.box C (ξb n) (rb n) i)) := by
  obtain ⟨δ₁, hδ₁, Kjac, hKjac, hCS⟩ :=
    exists_fakeCS_selectedFoliation (I := I) T μ hPres lam hlam K₀ du ds
  obtain ⟨δ₂, hδ₂, hRadius⟩ := exists_lemma52_plaque_radius_bound (M := M) lam hlam
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, Kjac, hKjac, ?_⟩
  intro δ hδ C hK hOpen hAffine hSmooth
  have h₁ := hδ.2.trans_le (min_le_left _ _)
  have h₂ := hδ.2.trans_le (min_le_right _ _)
  obtain ⟨α, hα, hCS⟩ := hCS δ ⟨hδ.1, h₁⟩ C hK hOpen hAffine hSmooth
  refine ⟨α, hα, ?_⟩
  intro τ hτ e he η hη hGap D hD β₀ γ K hγ hγα hK' C₀ hEM l r ξ lb rb ξb hSc hInverse sourceData hBoxes
    ε hε hε₁ hFactors hCover hCut
  have he₁ : e ≤ 1 := he.2.le.trans (by norm_num)
  have hPow (a b : ℕ) (hab : a ≤ b) : e ^ b ≤ e ^ a := pow_le_pow_of_le_one he.1.le he₁ hab
  have hE : 10 * e ^ 2 ≤ 1 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he.1.le he.2.le 2) (by norm_num)).trans (by norm_num)
  have hSmall : 10 * e ^ 1000 ≤ e ^ 10 := by
    calc
      _ ≤ 10 * e ^ 12 := mul_le_mul_of_nonneg_left (hPow 12 1000 (by decide)) (by norm_num)
      _ = (10 * e ^ 2) * e ^ 10 := by rw [show (12 : ℕ) = 2 + 10 by decide, pow_add]; ring
      _ ≤ 1 * e ^ 10 := mul_le_mul_of_nonneg_right hE (pow_nonneg he.1.le _)
      _ = _ := one_mul _
  have hSmall₁ : e ^ 1000 ≤ 1 / 10 := by
    have h' := hSmall.trans (pow_le_one₀ he.1.le he₁ (n := 10))
    linarith only [h']
  obtain ⟨Nm, hNm⟩ := GoodBoxesMixing.goodBoxes_mixing_with_chartOpen_at_precision T μ β₀ C₀ hEM lam δ
    du ds C hOpen γ (e ^ 10) (e ^ 1000) (pow_pos he.1 _) (pow_pos he.1 _) hSmall₁ hSmall
    l r ξ lb rb ξb hSc.1 hSc.2.1 hSc.smallO_goodBoxes_mixing τ hτ D hD
  obtain ⟨Ncs, hNcs⟩ :=
    hCS τ hτ e he η hη hGap D hD β₀ γ K hγ hγα hK' l r ξ lb rb ξb hSc hInverse
  obtain ⟨Λ, hΛ, hSize⟩ := hRadius δ ⟨hδ.1, h₂⟩ T μ du ds C τ hτ
  obtain ⟨Nb, hNb⟩ := eventually_atTop.mp (hBoxes.and hSc.1.eventually_width_le_radius)
  refine ⟨Λ, hΛ, max Nb (max Nm Ncs), ?_⟩
  intro n hn Bb hBb hSlope
  have hnM := ((le_max_left Nm Ncs).trans (le_max_right Nb _)).trans_lt hn
  have hnCS := ((le_max_right Nm Ncs).trans (le_max_right Nb _)).trans_lt hn
  obtain ⟨⟨B, hB, hSource, P, A, hA, hP8⟩, hrξ⟩ := hNb n ((le_max_left _ _).trans hn.le)
  have hMix := hNm n hnM B Bb hB hBb
  obtain ⟨J, hJ, hSel⟩ := hNcs n hnCS B Bb hB hBb hSlope A η hη.le P hP8 hMix
  let p (w : P.Ξ) := ∃ s : Finset (Fin Bb.N), ENNReal.ofReal (1 - ε) < μ (⋃ i ∈ s, Bb.box C (ξb n) (rb n) i) ∧
    ∀ i ∈ s, ApproxMul (1 + ε) (P.kernel w ((⇑T)^[n] ⁻¹' Bb.box C (ξb n) (rb n) i)) (μ (Bb.box C (ξb n) (rb n) i))
  have hEach (j : Fin B.N) (hj : j ∈ J) : ∀ᵐ w ∂P.quotient, P.boxIndex w = j → p w := by
    obtain ⟨Ij, Good, hCov, hOpenG, hGU, hSat, hMass, hPair, hF1, hF2, hF3⟩ := hSel j hj
    exact (ae_lemma51_E1_of_selectedFoliation hB hBb he hD (hSc.1.1 n).2.2 hε hε₁ hA hFactors hCover
      P hP8 n j Ij Good hOpenG hGU hSat hMass (fun i _ => hMix j i) hPair hF1 hF2).mono
      (fun _ h hw => by obtain ⟨s, _, hCov, hEqui⟩ := h hw; exact ⟨s, hCov, hEqui⟩)
  have hAll := (eventually_all_finset J).mpr hEach
  have hAE : ∀ᵐ w ∂P.quotient, P.boxIndex w ∈ J → p w :=
    hAll.mono (fun w hw hj => hw _ hj rfl)
  refine ⟨B, hB, hSource, P, fun H hH hExc => ?_⟩
  obtain ⟨P', lift, q, hq, hEq, _, hPiece, hCond, hTaken⟩ := exists_lemma51_pieces_of_selected_boxes hB he
    hε hε₁ hCut P (hSize hB (hSc.1.1 n).2.1 hrξ) J hJ hH hExc hAE
  refine ⟨P', q, lift, hq, hEq, hPiece, hCond, fun w => (hTaken w).1, fun w => ?_⟩
  rw [hCond w]
  exact (hTaken w).2


set_option maxRecDepth 8192 in
set_option synthInstance.maxHeartbeats 150000 in
include I in
/-- Lemma 5.1 with a prescribed sequence of exceptional sets. -/
theorem exists_lemma51_for_goodBoxDisintegrations (T : M ≃ₜ M) (μ : Measure M) [IsProbabilityMeasure μ]
    (hPres : MeasurePreserving T μ μ) (lam : ℝ) (hlam : 0 < lam) (K₀ : ℝ) (du ds : ℕ) :
    ∃ δ₀ > 0, ∃ Kjac > 0, ∀ δ ∈ Ioo 0 δ₀, ∀ C : LyapunovCharts T μ lam δ du ds,
      C.K ≤ K₀ → GoodBoxesMixing.ChartOpen C →
      UniformAffineChartTransitions C → UniformSmoothChartTransitions C →
      ∃ α > 0, ∀ τ > 0, ∀ e ∈ Ioo 0 (1 / 8 : ℝ), ∀ η > 0,
        Kjac * du * δ < Real.log (1 + η) / 2 →
        ∀ D > 0, ∀ (β₀ γ K : ℝ), 0 < γ → γ ≤ α → 0 ≤ K →
        ∀ C₀ : ℝ, EMBound 1 T μ C₀ β₀ →
        ∀ l r ξ lb rb ξb : ℕ → ℝ, FakeCSScales β₀ γ δ (du + ds) l r ξ lb rb ξb →
        SmallO (fun n => Real.exp (-(lam / 2 * n)) * ξb n) l →
        (∀ᶠ n in atTop, ∃ B : BoxFamily M du ds,
          IsGoodBoxFamily C τ (e ^ 1000) D γ (l n) (r n) (ξ n) B ∧
          ∃ (P : PlaqueDisintegration C B (ξ n) (r n) (l n) τ) (A : ℝ),
            A ≤ 1 / 2 ∧ P8On P γ A η (e ^ 1000) (du + ds)) →
        ∀ ε > 0, ε ≤ 1 →
        (1 + e ^ 10) * (1 - e ^ 5)⁻¹ * (1 - e ^ 1000)⁻¹ * (1 + e ^ 1000) ≤ 1 + ε ^ 2 / 32 →
        1 - ε ^ 2 / 32 < (1 - e ^ 2 * (1 - e ^ 1000)⁻¹) / (1 + e ^ 1000) →
        3 * e ^ 1000 + (2 * e ^ 80) / (ε / 2) < ε →
        ∀ Hs : ℕ → Set M, (∀ n, MeasurableSet (Hs n)) → (∀ n, μ (Hs n) < ENNReal.ofReal (e ^ 1000)) →
        ∃ Λ > 0, ∃ N, ∀ n > N, ∀ Bb : BoxFamily M du ds,
          IsGoodBoxFamily C τ (e ^ 1000) D γ (lb n) (rb n) (ξb n) Bb →
          (∀ i, ∀ y ∈ Bb.goodCenters C (ξb n) (rb n) (lb n) τ i,
            ∃ g : Eu du → Eu ds, Differentiable ℝ g ∧
              (C.chart (Bb.z i)).symm '' Bb.plaqueOf C (ξb n) (rb n) τ i y = hGraph (Bb.c i) (ξb n) g ∧
              ∀ a ∈ chartCube (Bb.c i).1 (ξb n), ‖fderiv ℝ g a‖ ≤ K * (ξb n) ^ γ) →
          ∃ (P : UnstablePieces C τ ε (Λ * ξ n)) (q : P.K → P.Ξ),
            @Measurable _ _ _ P.mΞ q ∧ (∀ w, P.piece w = Subtype.val '' (q ⁻¹' {w})) ∧
            (∀ w, P.cond w (Hs n) < ENNReal.ofReal ε) ∧
            ∀ w, ∃ Istar : Finset (Fin Bb.N),
              ENNReal.ofReal (1 - ε) < μ (⋃ i ∈ Istar, Bb.box C (ξb n) (rb n) i) ∧
              ∀ i ∈ Istar, ApproxMul (1 + ε)
                (P.cond w ((⇑T)^[n] ⁻¹' Bb.box C (ξb n) (rb n) i)) (μ (Bb.box C (ξb n) (rb n) i)) := by
  obtain ⟨δ₀, hδ₀, Kjac, hKjac, h⟩ :=
    exists_lemma51_for_goodBoxDisintegrations_with_labels (I := I) T μ hPres lam hlam K₀ du ds
  refine ⟨δ₀, hδ₀, Kjac, hKjac, fun δ hδ C hK hOpen hAffine hSmooth => ?_⟩
  obtain ⟨α, hα, h'⟩ := h δ hδ C hK hOpen hAffine hSmooth
  refine ⟨α, hα, ?_⟩
  intro τ hτ e he η hη hGap D hD β₀ γ K hγ hγα hK' C₀ hEM l r ξ lb rb ξb hSc hInverse hBoxes
    ε hε hε₁ hFactors hCover hCut Hs hHs hExc
  obtain ⟨Λ, hΛ, N, hN⟩ := h' τ hτ e he η hη hGap D hD β₀ γ K hγ hγα hK' C₀ hEM
    l r ξ lb rb ξb hSc hInverse (fun _ _ => True)
    (hBoxes.mono (fun _ ⟨B, hB, hP⟩ => ⟨B, hB, trivial, hP⟩)) ε hε hε₁ hFactors hCover hCut
  refine ⟨Λ, hΛ, N, fun n hn Bb hBb hSlope => ?_⟩
  obtain ⟨B, hB, _, Q, hN'⟩ := hN n hn Bb hBb hSlope
  obtain ⟨P, q, _, hq, hEq, _, _, hHs', hEqui⟩ := hN' (Hs n) (hHs n) (hExc n)
  exact ⟨P, q, hq, hEq, hHs', hEqui⟩

end RenormalisationCLT.Pesin.Maldonado
