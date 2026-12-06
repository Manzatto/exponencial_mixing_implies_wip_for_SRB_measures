import RenormalisationCLT.Pesin.Maldonado.Proofs.FakeCSFullCrossing
import RenormalisationCLT.Pesin.Maldonado.Proofs.FakeCSSelectedHolonomy
import RenormalisationCLT.Pesin.Maldonado.Proofs.FakeCSStripe
import RenormalisationCLT.Pesin.Maldonado.Proofs.FakeCSSubexp
import RenormalisationCLT.Pesin.Maldonado.Proofs.GoodBoxesPlaqueCharts

/-! The mass selection and the three estimates of Proposition 4.1. -/

open Set Filter Topology Metric MeasureTheory Manifold Bundle TopologicalSpace
open scoped Topology

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado

open BoxFamily

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [MetricSpace M] [MeasurableSpace M] [BorelSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
  [LocallyConnectedSpace M] [SeparableSpace M]

set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 1000000 in
include I in
/-- Assemble (4.3)–(4.9) and (F1)–(F3) for the two supplied families of good
boxes. The precision of the Jacobian comparison is independent of the
precision of the box and component selection. -/
theorem exists_fakeCS_selectedFoliation (T : M ≃ₜ M) (μ : Measure M) [IsProbabilityMeasure μ]
    (hPres : MeasurePreserving T μ μ) (lam : ℝ) (hlam : 0 < lam) (K₀ : ℝ) (du ds : ℕ) :
    ∃ δ₀ > 0, ∃ Kjac > 0, ∀ δ ∈ Ioo 0 δ₀, ∀ C : LyapunovCharts T μ lam δ du ds,
      C.K ≤ K₀ → GoodBoxesMixing.ChartOpen C →
      UniformAffineChartTransitions C → UniformSmoothChartTransitions C →
      ∃ α > 0, ∀ τ > 0, ∀ e ∈ Ioo 0 (1 / 8 : ℝ), ∀ η > 0,
        Kjac * du * δ < Real.log (1 + η) / 2 →
        ∀ D > 0, ∀ (β₀ γ K : ℝ), 0 < γ → γ ≤ α → 0 ≤ K →
        ∀ l r ξ lb rb ξb : ℕ → ℝ, FakeCSScales β₀ γ δ (du + ds) l r ξ lb rb ξb →
        SmallO (fun n => Real.exp (-(lam / 2 * n)) * ξb n) l →
        ∃ N, ∀ n > N, ∀ B Bb : BoxFamily M du ds,
          IsGoodBoxFamily C τ (e ^ 1000) D γ (l n) (r n) (ξ n) B →
          IsGoodBoxFamily C τ (e ^ 1000) D γ (lb n) (rb n) (ξb n) Bb →
          (∀ i, ∀ y ∈ Bb.goodCenters C (ξb n) (rb n) (lb n) τ i,
            ∃ g : Eu du → Eu ds, Differentiable ℝ g ∧
              (C.chart (Bb.z i)).symm '' Bb.plaqueOf C (ξb n) (rb n) τ i y = hGraph (Bb.c i) (ξb n) g ∧
              ∀ a ∈ chartCube (Bb.c i).1 (ξb n), ‖fderiv ℝ g a‖ ≤ K * (ξb n) ^ γ) →
          ∀ A₈ η₈, 0 ≤ η₈ → ∀ P : PlaqueDisintegration C B (ξ n) (r n) (l n) τ,
          P8On P γ A₈ η₈ (e ^ 1000) (du + ds) →
          (∀ j i, ApproxMul (1 + e ^ 10)
            (μ (B.box C (ξ n) (r n) j ∩ (⇑T)^[n] ⁻¹' Bb.box C (ξb n) (rb n) i))
            (μ (B.box C (ξ n) (r n) j) * μ (Bb.box C (ξb n) (rb n) i))) →
          ∃ J : Finset (Fin B.N), 1 - e ^ 80 < μ.real (⋃ j ∈ J, B.box C (ξ n) (r n) j) ∧
            ∀ j ∈ J, ∃ (Ij : Finset (Fin Bb.N)) (Good : Set M),
              let U := B.pullbackSet C Bb (ξ n) (r n) (ξb n) (rb n) n j Ij
              let L := B.fakeCSLeaf C Bb (ξ n) (r n) (ξb n) (rb n) n j Ij
              1 - e ^ 3 < μ.real (⋃ i ∈ Ij, Bb.box C (ξb n) (rb n) i) ∧
              IsOpen Good ∧ Good ⊆ U ∧
              (∀ x ∈ Good, connectedComponentIn U x ⊆ Good) ∧
              (1 - e ^ 2) * μ.real (B.box C (ξ n) (r n) j) ≤ μ.real Good ∧
              (∀ i ∈ Ij, let A := B.box C (ξ n) (r n) j ∩ (⇑T)^[n] ⁻¹' Bb.box C (ξb n) (rb n) i
                μ.real (A \ (Good ∩ B.plaqueUnion C (ξ n) (r n) (l n) τ j)) ≤ e ^ 5 * μ.real A) ∧
              (∀ x ∈ Good, IsMostlyVertical γ 1 (B.c j) (ξ n) (r n) ((C.chart (B.z j)).symm '' L x)) ∧
              HolonomyJacBoundOn (B.inChart C j (L '' Good)) (1 / 2) η (B.c j) (ξ n) (r n) ∧
              ∀ x ∈ Good, ∀ y ∈ L x, ∀ z ∈ L x, ∀ k ≤ n,
                dist ((⇑T)^[k] y) ((⇑T)^[k] z) ≤ τ⁻¹ ^ 2 * Real.exp (2 * Real.sqrt δ * k) * dist y z := by
  obtain ⟨δ₁, hδ₁, Kf, hKf, hF₁⟩ :=
    exists_fakeCS_mostlyVertical_of_component_reference (I := I) (M := M) lam hlam K₀
  obtain ⟨δ₂, hδ₂, hF₂⟩ := exists_fakeCS_selected_holonomy (T := T) (μ := μ) (du := du) (ds := ds) hlam
  obtain ⟨δ₃, hδ₃, hF₃⟩ := exists_fakeCS_subexp_of_component_reference (M := M) lam hlam K₀
  obtain ⟨Kjac, hKjac, δ₄, hδ₄, hBudget⟩ := exists_projectedSlope_budget lam hlam
  refine ⟨min (min δ₁ δ₂) (min (min δ₃ δ₄) (2 * Kf)⁻¹), by positivity, Kjac, hKjac, ?_⟩
  intro δ hδ C hK hOpen hAffine hTrans
  have hδa := hδ.2.trans_le (min_le_left _ _)
  have hδb := hδ.2.trans_le (min_le_right _ _)
  have hδc := hδb.trans_le (min_le_left _ _)
  have hFirst : δ < δ₁ := hδa.trans_le (min_le_left _ _)
  have hSecond : δ < δ₂ := hδa.trans_le (min_le_right _ _)
  have hThird : δ < δ₃ := hδc.trans_le (min_le_left _ _)
  have hFourth : δ < δ₄ := hδc.trans_le (min_le_right _ _)
  have hKsmall : 2 * (Kf * δ) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left (hδb.trans_le (min_le_right _ _)).le (by positivity : 0 ≤ 2 * Kf)
    rw [mul_inv_cancel₀ (by positivity : 0 < 2 * Kf).ne', mul_assoc] at h
    exact h
  obtain ⟨α, hα, hF₁⟩ := hF₁ δ ⟨hδ.1, hFirst⟩ T μ du ds C hK hOpen hAffine
  refine ⟨α, hα, ?_⟩
  intro τ hτ e he η hη hGap D hD β₀ γ K hγ hγα hSlope l r ξ lb rb ξb hSc hInverse
  obtain ⟨σ, hσ, hStripe⟩ := exists_uniform_stripe_mass_le (C := C) τ (e ^ 1000) hτ
    (pow_nonneg he.1.le _) (pow_pos he.1 10)
  let logη := Real.log (1 + η)
  have hLogη : 0 < logη := Real.log_pos (by linarith only [hη])
  let a := min (1 / 4) (logη / (32 * (du + 1)))
  have ha : 0 < a := lt_min (by norm_num) (div_pos hLogη (by positivity))
  have ha₁ : a ≤ 1 / 4 := min_le_left _ _
  have hCharge : 4 * (du : ℝ) * (a + a) ≤ logη / 4 := by
    have hDen : 0 < 32 * ((du : ℝ) + 1) := by positivity
    have hA := (le_div_iff₀ hDen).mp (min_le_right (1 / 4) _ : a ≤ logη / (32 * (du + 1)))
    nlinarith only [hA, ha.le]
  obtain ⟨N₁, hN₁⟩ := hF₁ τ hτ σ hσ.1 a ha (e ^ 1000) D β₀ γ K hγ.le hSlope l r ξ lb rb ξb hSc hInverse
  obtain ⟨N₃, hN₃⟩ := hF₃ δ ⟨hδ.1, hThird⟩ T μ du ds C hK hOpen hTrans τ hτ D
    (e ^ 1000) β₀ γ hγ.le l r ξ lb rb ξb hSc
  let p := Real.exp (lam - δ) - δ
  let q := (Real.exp δ + 2 * δ) / p
  let η' := Real.exp (logη / 2) - 1
  have hη' : Real.log (1 + η') = logη / 2 := by
    rw [show 1 + η' = Real.exp (logη / 2) by dsimp [η']; ring, Real.log_exp]
  have hMem : (du : ℝ) / p * δ * (2 / (1 - q)) < Real.log (1 + η') := by
    rw [hη']
    exact (hBudget δ ⟨hδ.1, hFourth⟩ du).2.2.trans_lt hGap
  have hWidth : Tendsto (fun n : ℕ => r n * Real.exp (Real.sqrt δ * n)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (hSc.tendsto_width_mul_exp hγ.le hδ.1.le)
      (Eventually.of_forall (fun n => mul_nonneg (hSc.1.1 n).2.1.le (Real.exp_pos _).le)) ?_
    exact Eventually.of_forall (fun n => mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith [Real.sqrt_nonneg δ]) (Nat.cast_nonneg n)))
      (hSc.1.1 n).2.1.le)
  have hBudget' := eventually_projectedOrbit_distortion_le (d := du) (K := 4) C.α₂_pos
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)) tendsto_const_nhds hWidth hMem
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp hBudget'
  refine ⟨max N₁ (max N₂ N₃), ?_⟩
  intro n hn B Bb hB hBb hSlopeb A₈ η₈ hη₈ P hP8 hMix
  have hN₁n := (le_max_left N₁ (max N₂ N₃)).trans_lt hn
  have hN₂n := ((le_max_left N₂ N₃).trans (le_max_right N₁ _)).trans hn.le
  have hN₃n := ((le_max_right N₂ N₃).trans (le_max_right N₁ _)).trans_lt hn
  have hDet : 4 * (du : ℝ) * (a + a) + du / p * δ * ((1 + (2 * δ / p) / (1 - q)) *
      ((4 * (r n * Real.exp (Real.sqrt δ * n))) ^ C.α₂ / (Real.exp (Real.sqrt δ * C.α₂) - 1)) +
      2 / (1 - q)) ≤ Real.log (1 + η) := by
    have hh := hN₂ n hN₂n
    simp only [add_zero, mul_zero, zero_add, hη'] at hh
    linarith only [hh, hCharge, hLogη]
  obtain ⟨_, hr, hξ⟩ := hSc.1.1 n
  have hQMeas (j : Fin B.N) : MeasurableSet (B.plaqueUnion C (ξ n) (r n) (l n) τ j) := by
    have heq : B.box C (ξ n) (r n) j ∩ (⋃ i, B.plaqueUnion C (ξ n) (r n) (l n) τ i) =
        B.plaqueUnion C (ξ n) (r n) (l n) τ j := by
      ext u
      constructor
      · rintro ⟨hu, hv⟩
        obtain ⟨i, hi⟩ := mem_iUnion.mp hv
        by_cases hij : i = j
        · subst i
          exact hi
        · exact False.elim ((Set.disjoint_left.mp (hB.disjoint hij)) (plaqueUnion_subset_box i hi) hu)
      · exact fun hu => ⟨plaqueUnion_subset_box j hu, mem_iUnion.mpr ⟨j, hu⟩⟩
    rw [← heq]
    exact (hB.measurableSet_box j).inter P.measurableSet_union
  obtain ⟨J, hJ, hSel⟩ := exists_fakeCS_referenceComponents he.1 he.2 hσ.1.le hB hBb hD hξ hPres n hQMeas
    (hStripe hB hξ hr A₈ η₈ hη₈ P hP8) hMix
  refine ⟨J, hJ, fun j hj => ?_⟩
  obtain ⟨Ij, Good, hCov, hOpenG, hGU, hRef, hMass, hPair⟩ := hSel j hj
  let U := B.pullbackSet C Bb (ξ n) (r n) (ξb n) (rb n) n j Ij
  let L := B.fakeCSLeaf C Bb (ξ n) (r n) (ξb n) (rb n) n j Ij
  have hModel (x : M) (hx : x ∈ Good) :
      ∃ w ∈ C.pesinSet τ, ∃ i ∈ Ij, w ∈ connectedComponentIn U x ∧
        (⇑T)^[n] w ∈ Bb.goodCenters C (ξb n) (rb n) (lb n) τ i ∧
        (∃ ψ : Eu ds → Eu du, IsC1Hol α (Kf * δ) ψ ∧
          MapsTo ψ (closure (chartCube (B.c j).2 (r n))) (chartCube (B.c j).1 (ξ n)) ∧
          (C.chart (B.z j)).symm '' L x = vGraph (B.c j) (r n) ψ) ∧
        Nonempty (FakeCSComponentModel C (ξ n) (r n) (ξb n) (rb n) a n j Ij i x w) := by
    obtain ⟨w, hw, hwK⟩ := (hRef x hx).2
    have hwValid : w ∈ C.pesinSet τ ∧ (⇑T)^[n] w ∈ C.pesinSet τ ∧
        ∃ i, (⇑T)^[n] w ∈ Bb.coreBox C (ξb n) (rb n) (lb n) i := by
      have hBad := hwK.1.1.2
      simpa [badReferenceSet] using hBad
    obtain ⟨hwτ, hwnτ, i₀, hCore⟩ := hwValid
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hGU hx).2
    have hwi := component_mapsTo_box hBb (hGU hx) hxi hw
    have hii : i₀ = i := by
      by_contra hne
      exact (Set.disjoint_left.mp (hBb.disjoint hne)) (coreBox_subset_box _ hCore) hwi
    have hTerm : (⇑T)^[n] w ∈ Bb.goodCenters C (ξb n) (rb n) (lb n) τ i := ⟨hii ▸ hCore, hwnτ⟩
    exact ⟨w, hwτ, i, hi, hw, hTerm,
      hN₁ n hN₁n B Bb hB hBb j Ij (hGU hx) hw hwτ hwK.2 hwK.1.2 i hi hTerm (hSlopeb i _ hTerm)⟩
  refine ⟨Ij, Good, hCov, hOpenG, hGU, fun x hx => (hRef x hx).1, hMass, hPair, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨w, _, i, hi, hw, hTerm, ⟨ψ, hψ, hMargin, hEq⟩, hModel⟩ := hModel x hx
    have hg := hψ.mono_exponent hγ hγα
    refine ⟨ψ, ⟨hg.1, fun a => (hg.2.1 a).trans hKsmall, ?_⟩, fun a ha => hMargin (subset_closure ha), hEq⟩
    intro u v
    exact (hg.2.2 u v).trans (mul_le_mul_of_nonneg_right hKsmall (Real.rpow_nonneg (norm_nonneg (u - v)) γ))
  · apply hF₂ δ ⟨hδ.1, hSecond⟩ C hB hBb hr.le hξ ha₁ (by linarith only [hη])
      (show Kf * δ ≤ 1 by linarith only [hKsmall]) n j Ij Good hGU (fun x hx => (hRef x hx).1)
    · intro x hx
      obtain ⟨w, hwτ, i, hi, hw, hTerm, hGraph, hM⟩ := hModel x hx
      exact ⟨w, hwτ.1, i, hi, hM⟩
    · intro x hx
      obtain ⟨w, hwτ, i, hi, hw, hTerm, hGraph, hM⟩ := hModel x hx
      exact hGraph
    · exact hDet
  · intro x hx
    obtain ⟨w, hwτ, i, hi, hw, hTerm, hGraph, hM⟩ := hModel x hx
    exact hN₃ n hN₃n B Bb hB hBb j Ij (hGU hx) hw hwτ hTerm.2 i hi (coreBox_subset_box i hTerm.1)

end RenormalisationCLT.Pesin.Maldonado
