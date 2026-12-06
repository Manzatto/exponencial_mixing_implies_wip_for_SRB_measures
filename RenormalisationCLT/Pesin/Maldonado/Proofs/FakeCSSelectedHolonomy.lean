import RenormalisationCLT.Pesin.Maldonado.Proofs.FakeCSComponentHolonomy
import RenormalisationCLT.Pesin.Maldonado.Proofs.Lemma52B1
import RenormalisationCLT.Pesin.Maldonado.Proofs.FakeCSVertical

/-! The label description of the fake leaves on the selected open components. -/

open Set MeasureTheory TopologicalSpace
open scoped NNReal

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado

open BoxFamily

variable {M : Type*} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
  {T : M ≃ₜ M} {μ : Measure M} {du ds : ℕ} {lam δ : ℝ}
  {C : LyapunovCharts T μ lam δ du ds} {B Bb : BoxFamily M du ds}
  {τ ε D γ l r ξ lb rb ξb : ℝ}

private theorem box_subset_chartTarget (hB : IsGoodBoxFamily C τ ε D γ l r ξ B) (j : Fin B.N) :
    B.box C ξ r j ⊆ (C.chart (B.z j)).target := by
  rintro _ ⟨p, hp, rfl⟩
  exact (C.chart (B.z j)).map_source (C.ball_subset_source _ (hB.center_mem j).1 (hB.hat_subset j hp))

/-- In source coordinates, the leaves in one pullback component are the
fibres of its terminal unstable label. -/
theorem inChart_fakeCSLeaf_eq_component_label
    (hB : IsGoodBoxFamily C τ ε D γ l r ξ B) (hBb : IsGoodBoxFamily C τ ε D γ lb rb ξb Bb)
    {n : ℕ} {j : Fin B.N} {Ij : Finset (Fin Bb.N)} {i : Fin Bb.N} (hi : i ∈ Ij) {x y : M}
    (hy : y ∈ connectedComponentIn (B.pullbackSet C Bb ξ r ξb rb n j Ij) x)
    (hBox : ∀ z ∈ connectedComponentIn (B.pullbackSet C Bb ξ r ξb rb n j Ij) x,
      (⇑T)^[n] z ∈ Bb.box C ξb rb i) :
    let U := B.pullbackSet C Bb ξ r ξb rb n j Ij
    let e := C.chart (B.z j)
    let label (p : Coord du ds) := ((C.chart (Bb.z i)).symm ((⇑T)^[n] (e p))).1
    e.symm '' B.fakeCSLeaf C Bb ξ r ξb rb n j Ij y =
      (e.symm '' connectedComponentIn U x) ∩ label ⁻¹' {label (e.symm y)} := by
  let U := B.pullbackSet C Bb ξ r ξb rb n j Ij
  let e := C.chart (B.z j)
  let label (p : Coord du ds) := ((C.chart (Bb.z i)).symm ((⇑T)^[n] (e p))).1
  have hInv (z : M) (hz : z ∈ connectedComponentIn U x) : e (e.symm z) = z :=
    e.right_inv (box_subset_chartTarget hB j (connectedComponentIn_subset U x hz).1)
  change e.symm '' B.fakeCSLeaf C Bb ξ r ξb rb n j Ij y =
    (e.symm '' connectedComponentIn U x) ∩ label ⁻¹' {label (e.symm y)}
  rw [fakeCSLeaf_eq_component_inter_preimage_vertLeaf hBb hi (hBox y hy), ← connectedComponentIn_eq hy]
  ext p
  constructor
  · rintro ⟨z, ⟨hz, hVert⟩, rfl⟩
    refine ⟨mem_image_of_mem _ hz, ?_⟩
    change label (e.symm z) = label (e.symm y)
    simpa only [label, hInv _ hz, hInv _ hy] using hVert.2.2
  · rintro ⟨⟨z, hz, rfl⟩, hLabel⟩
    change label (e.symm z) = label (e.symm y) at hLabel
    exact ⟨z, ⟨hz, hBox y hy, hBox z hz, by simpa only [label, hInv _ hz, hInv _ hy] using hLabel⟩, rfl⟩

variable [LocallyConnectedSpace M] [SeparableSpace M]

/-- Assemble the Jacobian comparisons over the distinct selected components. -/
theorem exists_fakeCS_selected_holonomy (hlam : 0 < lam) :
    ∃ δ₀ > 0, ∀ δ ∈ Ioo 0 δ₀, ∀ (C : LyapunovCharts T μ lam δ du ds),
      ∀ {B Bb : BoxFamily M du ds} {τ ε D γ l r ξ lb rb ξb eAffine η Kf α : ℝ},
      IsGoodBoxFamily C τ ε D γ l r ξ B → IsGoodBoxFamily C τ ε D γ lb rb ξb Bb →
      0 ≤ r → 0 < ξ → eAffine ≤ 1 / 4 → 0 < 1 + η → Kf * δ ≤ 1 →
      ∀ (n : ℕ) (j : Fin B.N) (Ij : Finset (Fin Bb.N)) (Good : Set M),
      let U := B.pullbackSet C Bb ξ r ξb rb n j Ij
      Good ⊆ U → (∀ x ∈ Good, connectedComponentIn U x ⊆ Good) →
      (∀ x ∈ Good, ∃ w ∈ C.reg, ∃ i ∈ Ij, Nonempty (FakeCSComponentModel C ξ r ξb rb eAffine n j Ij i x w)) →
      (∀ x ∈ Good, ∃ ψ : Eu ds → Eu du, IsC1Hol α (Kf * δ) ψ ∧
        MapsTo ψ (closure (chartCube (B.c j).2 r)) (chartCube (B.c j).1 ξ) ∧
        (C.chart (B.z j)).symm '' B.fakeCSLeaf C Bb ξ r ξb rb n j Ij x = vGraph (B.c j) r ψ) →
      let p := Real.exp (lam - δ) - δ
      let q := (Real.exp δ + 2 * δ) / p
      4 * du * (eAffine + eAffine) + du / p * δ * ((1 + (2 * δ / p) / (1 - q)) *
        ((4 * (r * Real.exp (Real.sqrt δ * n))) ^ C.α₂ / (Real.exp (Real.sqrt δ * C.α₂) - 1)) +
        2 / (1 - q)) ≤ Real.log (1 + η) →
      HolonomyJacBoundOn (B.inChart C j ((B.fakeCSLeaf C Bb ξ r ξb rb n j Ij) '' Good))
        (1 / 2) η (B.c j) ξ r := by
  classical
  obtain ⟨δ₀, hδ₀, hHol⟩ := exists_fakeCS_holonomy_of_component_models
    (T := T) (μ := μ) (du := du) (ds := ds) hlam
  refine ⟨δ₀, hδ₀, ?_⟩
  intro δ hδ C B Bb τ ε D γ l r ξ lb rb ξb eAffine η Kf α hB hBb hr hξ hAffine hη hKf n j Ij Good
  dsimp only
  intro hGood hSat hData hGraphs hDet
  let U := B.pullbackSet C Bb ξ r ξb rb n j Ij
  have hU : IsOpen U := (isOpen_box_of_goodFamily hB j).inter
    ((isOpen_iUnion fun i => isOpen_iUnion fun _ : i ∈ Ij => isOpen_box_of_goodFamily hBb i).preimage
      (T.continuous.iterate n))
  let ι := (connectedComponentIn U '' Good : Set (Set M))
  let : Countable ι := (countable_good_components hU hGood).to_subtype
  have hRep (k : ι) : ∃ x ∈ Good, connectedComponentIn U x = k.1 := k.2
  choose x hx hComp using hRep
  choose w hw i hi hM using fun k => hData (x k) (hx k)
  let e := C.chart (B.z j)
  let W (k : ι) := e.symm '' connectedComponentIn U (x k)
  let label (k : ι) (p : Coord du ds) := ((C.chart (Bb.z (i k))).symm ((⇑T)^[n] (e p))).1
  let L := B.fakeCSLeaf C Bb ξ r ξb rb n j Ij
  let 𝓛 := B.inChart C j (L '' Good)
  have hInto (k : ι) : connectedComponentIn U (x k) ⊆ e.symm.source :=
    fun z hz => box_subset_chartTarget hB j (connectedComponentIn_subset U _ hz).1
  have hOpen (k : ι) : IsOpen (W k) :=
    e.symm.isOpen_image_of_subset_source hU.connectedComponentIn (hInto k)
  have hDisj : Pairwise (Function.onFun Disjoint W) := by
    intro k m hkm
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨y, hy, rfl⟩ ⟨z, hz, heq⟩
    have hzy := e.symm.injOn (hInto m hz) (hInto k hy) heq
    subst z
    exact hkm (Subtype.ext ((hComp k).symm.trans
      (((connectedComponentIn_eq hy).trans (connectedComponentIn_eq hz).symm).trans (hComp m))))
  have hLabel (k : ι) (y : M) (hy : y ∈ connectedComponentIn U (x k)) :
      e.symm '' L y = W k ∩ label k ⁻¹' {label k (e.symm y)} :=
    inChart_fakeCSLeaf_eq_component_label hB hBb (hi k) hy (hM k).some.terminal_box
  apply hHol δ hδ C hB hr hAffine hη n j Ij x w i hw hM hOpen hDisj 𝓛
  · rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    let k : ι := ⟨connectedComponentIn U y, mem_image_of_mem _ hy⟩
    have hyk : y ∈ connectedComponentIn U (x k) := by
      rw [hComp k]
      exact mem_connectedComponentIn (hGood hy)
    exact ⟨k, _, hLabel k y hyk⟩
  · rintro k _ ⟨y, hy, rfl⟩
    rw [← hLabel k y hy]
    exact ⟨L y, ⟨y, hSat (x k) (hx k) hy, rfl⟩, rfl⟩
  · rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    obtain ⟨v, hv, hV, hEq⟩ := hGraphs y hy
    refine ⟨v, lipschitzWith_of_nnNorm_fderiv_le (hv.1.differentiable one_ne_zero) ?_, hV, hEq⟩
    exact fun b => NNReal.coe_le_coe.mp ((hv.2.1 b).trans hKf)
  · exact hξ
  · exact hDet

end RenormalisationCLT.Pesin.Maldonado
