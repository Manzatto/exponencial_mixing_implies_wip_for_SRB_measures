import RenormalisationCLT.Pesin.Maldonado.Proofs.GoodBoxesLeafComparison
import RenormalisationCLT.Pesin.Maldonado.Proofs.GoodBoxesAmbientComparison

/-! The product estimate in a fixed block of coherent Lyapunov charts. -/

open Set Metric Filter MeasureTheory Topology Manifold Bundle
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado.BoxFamily

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [MeasurableSpace M] [BorelSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
  {T : M ≃ₘ^1⟮I, I⟯ M} {μ : Measure M} {lam δ : ℝ} {du ds : ℕ}
  {C : LyapunovCharts T.toHomeomorph μ lam δ du ds}

/-- In coherent charts the two volume comparisons of P8 follow from small
boxes and small plaque slopes. The SRB comparison and the specified
holonomy accuracy then give the product estimate. -/
theorem exists_p8On_of_coherent_charts (hC : HasCoherentAffineCharts (I := I) C)
    {γ A η ε : ℝ} (hA : 0 < A) (hη : 0 < η) (hBudget : (1 + η) ^ 5 ≤ 1 + ε) :
    ∃ τ₀ > 0, ∀ τ ∈ Ioo 0 τ₀, ∃ b > 0, ∃ ℓ > 0,
      ∀ {B : BoxFamily M du ds} {ξ r l : ℝ},
        ∀ P : PlaqueDisintegration C B ξ r l τ,
      Pairwise (Function.onFun Disjoint (B.box C ξ r)) →
      (∀ i, B.z i ∈ C.pesinSet τ) → (∀ i, B.hat ξ r i ⊆ ball 0 b) →
      0 < ξ → 0 < r →
      ∀ g : Fin B.N → P.Ξ → Eu du → Eu ds,
      (∀ i w, P.boxIndex w = i →
        (C.chart (B.z i)).symm '' B.plaqueOf C ξ r τ i (P.ctr w) = hGraph (B.c i) ξ (g i w)) →
      (∀ i w, P.boxIndex w = i → ContDiff ℝ 1 (g i w)) →
      (∀ i w, P.boxIndex w = i → ∀ a ∈ chartCube (B.c i).1 ξ, ‖fderiv ℝ (g i w) a‖ ≤ ℓ) →
      (∀ i w, P.boxIndex w = i →
        MapsTo (g i w) (closure (chartCube (B.c i).1 ξ)) (chartCube (B.c i).2 r)) →
      (∀ i {S : Set M}, MeasurableSet S →
        ∀ᵐ w ∂P.quotient, P.boxIndex w = i → ApproxMul (1 + η) (P.kernel w S)
          (μH[(du : ℝ)] (S ∩ B.plaqueOf C ξ r τ i (P.ctr w)) / μH[(du : ℝ)] (B.plaqueOf C ξ r τ i (P.ctr w)))) →
      P8On P γ A η ε (du + ds) := by
  obtain ⟨τL, hτL, hLeaf⟩ := exists_uniform_leafVolumeComparison_of_coherent hC hη
  obtain ⟨τV, hτV, hVol⟩ := exists_uniform_ambientVolumeComparison_of_coherent hC hη
  refine ⟨min τL τV, lt_min hτL hτV, fun τ hτ => ?_⟩
  have hτ₂ : τ ∈ Ioo 0 τL := ⟨hτ.1, hτ.2.trans_le (min_le_left _ _)⟩
  have hτ₃ : τ ∈ Ioo 0 τV := ⟨hτ.1, hτ.2.trans_le (min_le_right _ _)⟩
  obtain ⟨bL, hbL, ℓ₀, hℓ₀, hGeo⟩ := hLeaf τ hτ₂
  obtain ⟨bV, hbV, hAmbient⟩ := hVol τ hτ₃
  let k : ℝ≥0 := 1 / 2
  have hk : k < 1 := by norm_num [k]
  have hkpos : 0 < (k : ℝ) := by norm_num [k]
  let b := min (min bL bV) τ
  let ℓ := min ℓ₀ (min A k)
  refine ⟨b, lt_min (lt_min hbL hbV) hτ.1, ℓ, lt_min hℓ₀ (lt_min hA hkpos), ?_⟩
  intro B ξ r l P hDisj hCenter hSmall hξ hr g hg hSmooth hSlope hMargin hDensity
  have hSrc (i : Fin B.N) : B.hat ξ r i ⊆ (C.chart (B.z i)).source :=
    (hSmall i).trans ((ball_subset_ball ((min_le_right _ _).trans (hCenter i).2)).trans
      (C.ball_subset_source _ (hCenter i).1))
  have hBox (i : Fin B.N) : MeasurableSet (B.box C ξ r i) :=
    ((C.chart (B.z i)).isOpen_image_of_subset_source
      ((isOpen_chartCube _ _).prod (isOpen_chartCube _ _)) (hSrc i)).measurableSet
  refine p8On_of_plaque_comparisons P hDisj hSrc hBox hξ hr hA.le hη hBudget g hk hSmooth
    (fun i w hw a ha => (hSlope i w hw a ha).trans (min_le_right _ _)) hMargin hDensity ?_ ?_
  · intro i S hS hSBox
    refine Filter.Eventually.of_forall fun w hw => ?_
    exact hGeo B i (hCenter i) ((hSmall i).trans (ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))))
      (hg i w hw) (hSmooth i w hw) (fun _ ha => hMargin i w hw (subset_closure ha))
      (fun a ha => (hSlope i w hw a ha).trans (min_le_left _ _)) hS hSBox
  · intro i S hS hSBox
    exact hAmbient B i (hCenter i)
      ((hSmall i).trans (ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)))) hS hSBox

end RenormalisationCLT.Pesin.Maldonado.BoxFamily
