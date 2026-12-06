import RenormalisationCLT.Pesin.Maldonado.Proofs.FakeCSProjectedHolonomy
import RenormalisationCLT.Pesin.Maldonado.Proofs.FakeCSComponentModel

open Set Filter Topology MeasureTheory
open scoped ContDiff NNReal

namespace RenormalisationCLT.Pesin.Maldonado

variable {M : Type*} [MetricSpace M] [MeasurableSpace M]
  {T : M ≃ₜ M} {μ : Measure M} {du ds : ℕ} {lam : ℝ}

/-- The affine model of each good component supplies the derivatives and
log-Jacobian comparison in the actual box charts. The geometric crossing
and the logarithmic accuracy enter separately. -/
theorem exists_fakeCS_holonomy_of_component_models (hlam : 0 < lam) :
    ∃ δ₀ > 0, ∀ δ ∈ Ioo 0 δ₀, ∀ (C : LyapunovCharts T μ lam δ du ds),
      ∀ {B Bb : BoxFamily M du ds} {τ ε D γ l r ξ rb ξb eAffine η : ℝ},
      IsGoodBoxFamily C τ ε D γ l r ξ B →
      0 ≤ r → eAffine ≤ 1 / 4 → 0 < 1 + η →
      ∀ n (j : Fin B.N) (Ij : Finset (Fin Bb.N)) {ι : Type*} [Countable ι],
      ∀ (x w : ι → M) (i : ι → Fin Bb.N),
      (∀ k, w k ∈ C.reg) →
      (∀ k, Nonempty (FakeCSComponentModel C ξ r ξb rb eAffine n j Ij (i k) (x k) (w k))) →
      let U := B.pullbackSet C Bb ξ r ξb rb n j Ij
      let e := C.chart (B.z j)
      let W (k : ι) := e.symm '' connectedComponentIn U (x k)
      let label (k : ι) (p : Coord du ds) :=
        ((C.chart (Bb.z (i k))).symm ((⇑T)^[n] (e p))).1
      (∀ k, IsOpen (W k)) → Pairwise (Function.onFun Disjoint W) →
      ∀ 𝓛 : Set (Set (Coord du ds)),
      (∀ L ∈ 𝓛, ∃ k t, L = W k ∩ label k ⁻¹' {t}) →
      (∀ k p, p ∈ W k → W k ∩ label k ⁻¹' {label k p} ∈ 𝓛) →
      (∀ L ∈ 𝓛, ∃ v : Eu ds → Eu du, LipschitzWith 1 v ∧
        MapsTo v (closure (chartCube (B.c j).2 r)) (chartCube (B.c j).1 ξ) ∧ L = vGraph (B.c j) r v) →
      0 < ξ →
      let p := Real.exp (lam - δ) - δ
      let q := (Real.exp δ + 2 * δ) / p
      4 * du * (eAffine + eAffine) + du / p * δ * ((1 + (2 * δ / p) / (1 - q)) *
        ((4 * (r * Real.exp (Real.sqrt δ * n))) ^ C.α₂ / (Real.exp (Real.sqrt δ * C.α₂) - 1)) +
        2 / (1 - q)) ≤ Real.log (1 + η) →
      HolonomyJacBoundOn 𝓛 (1 / 2) η (B.c j) ξ r := by
  classical
  obtain ⟨δ₀, hδ₀, hDist⟩ :=
    exists_projectedOrbit_deriv_distortion (T := T) (μ := μ) (du := du) (ds := ds) hlam
  refine ⟨δ₀, hδ₀, ?_⟩
  intro δ hδ C B Bb τ ε D γ l r ξ rb ξb eAffine η hB hr hAffine hη n j Ij ι hι x w i hw hModel
  dsimp only
  intro hOpen hDisj 𝓛 hLeaf hFiber hVertical hξ hBound
  let U := B.pullbackSet C Bb ξ r ξb rb n j Ij
  let e := C.chart (B.z j)
  let W (k : ι) := e.symm '' connectedComponentIn U (x k)
  let label (k : ι) (p : Coord du ds) :=
    ((C.chart (Bb.z (i k))).symm ((⇑T)^[n] (e p))).1
  let model (k : ι) := Classical.choice (hModel k)
  have hRead (k : ι) (p : Coord du ds) (hp : p ∈ W k) :
      e p ∈ connectedComponentIn U (x k) ∧ e.symm (e p) = p := by
    obtain ⟨y, hy, rfl⟩ := hp
    have hyB := (connectedComponentIn_subset U _ hy).1
    have hyT : y ∈ e.target := by
      obtain ⟨q, hq, rfl⟩ := hyB
      exact e.map_source (C.ball_subset_source _ (hB.center_mem j).1 (hB.hat_subset j hq))
    rw [e.right_inv hyT]
    exact ⟨hy, rfl⟩
  apply holonomyJacBoundOn_of_component_labels hη W label hOpen hDisj hLeaf hFiber
  · intro g hg hs hInto L hL
    obtain ⟨v, hv, hV, rfl⟩ := hVertical L hL
    exact existsUnique_hGraph_inter_vGraph_of_vertical_margin hξ hg hs hv hInto hV
  · intro g₁ g₂ hg₁ hg₂ hSlope₁ hSlope₂ k
    let W₁ := chartCube (B.c j).1 ξ ∩ (fun a => (a, g₁ a)) ⁻¹' W k
    let W₂ := chartCube (B.c j).1 ξ ∩ (fun a => (a, g₂ a)) ⁻¹' W k
    have hOpen₁ : IsOpen W₁ := (isOpen_chartCube _ _).inter
      ((hOpen k).preimage (continuous_id.prodMk hg₁.continuous))
    have hOpen₂ : IsOpen W₂ := (isOpen_chartCube _ _).inter
      ((hOpen k).preimage (continuous_id.prodMk hg₂.continuous))
    let proj := projectedOrbitLabel C (w k) n (model k).sourceLinear (model k).terminalLinear
      (model k).sourceOffset (model k).terminalOffset
    have hEq (g : Eu du → Eu ds) (a : Eu du) (ha : (a, g a) ∈ W k) :
        proj g a = label k (a, g a) := by
      obtain ⟨hComp, he⟩ := hRead k (a, g a) ha
      have hSource := (model k).source_eq _ hComp
      have hTerm := (model k).terminal_label _ hComp
      rw [hSource, he] at hTerm
      exact hTerm
    obtain ⟨D₁, D₂, h₁, h₂, hLog⟩ :=
      hDist δ hδ C (w k) (hw k) n (model k).source_near_id (model k).terminal_near_id hAffine
        (hAffine.trans (by norm_num)) (model k).sourceOffset (model k).terminalOffset g₁ g₂ hg₁ hg₂ W₁ W₂
        (fun a ha => hSlope₁ a ha.1) (fun b hb => hSlope₂ b hb.1)
        (K := 4) (r := r) (c := Real.sqrt δ) (by norm_num) hr (Real.sqrt_pos.2 hδ.1)
        (fun a ha b hb he k' hk' => by
          obtain ⟨hCa, hEa⟩ := hRead k (a, g₁ a) ha.2
          obtain ⟨hCb, hEb⟩ := hRead k (b, g₂ b) hb.2
          have hSep := (model k).separation _ hCa _ hCb
            ((hEq g₁ a ha.2).symm.trans (he.trans (hEq g₂ b hb.2))) k' hk'.le
          rwa [(model k).source_eq _ hCa, (model k).source_eq _ hCb, hEa, hEb] at hSep)
    refine ⟨D₁, D₂, ?_, ?_, ?_⟩
    · intro a ha haW
      apply (h₁ a ⟨ha, haW⟩).congr_of_eventuallyEq
      filter_upwards [hOpen₁.mem_nhds (show a ∈ W₁ from ⟨ha, haW⟩)] with b hb
      exact hEq g₁ b hb.2
    · intro b hb hbW
      apply (h₂ b ⟨hb, hbW⟩).congr_of_eventuallyEq
      filter_upwards [hOpen₂.mem_nhds (show b ∈ W₂ from ⟨hb, hbW⟩)] with a ha
      exact hEq g₂ a ha.2
    · intro a ha haW b hb hbW he
      exact (hLog a ⟨ha, haW⟩ b ⟨hb, hbW⟩
        ((hEq g₁ a haW).trans (he.trans (hEq g₂ b hbW).symm))).trans hBound

end RenormalisationCLT.Pesin.Maldonado
