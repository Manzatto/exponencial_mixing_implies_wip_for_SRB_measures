import RenormalisationCLT.Pesin.Maldonado.Proofs.FakeCSVertical
import RenormalisationCLT.Pesin.Maldonado.Proofs.Lemma52Saturation
import RenormalisationCLT.Pesin.Maldonado.Proofs.Lemma52EffectiveBounds

/-! The reference section of a fake foliation defines a Borel projection. -/

open Set MeasureTheory TopologicalSpace
open scoped NNReal

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado

open BoxFamily

variable {M : Type*} [MetricSpace M] [MeasurableSpace M] [BorelSpace M] [StandardBorelSpace M]
  [LocallyConnectedSpace M] [SeparableSpace M]
  {T : M ≃ₜ M} {μ : Measure M} {du ds : ℕ} {lam δ : ℝ}
  {C : LyapunovCharts T μ lam δ du ds} {B Bb : BoxFamily M du ds}
  {τ ε D γ l r ξ lb rb ξb : ℝ} {n : ℕ} {j : Fin B.N} {Ij : Finset (Fin Bb.N)}

/-- Each leaf meets the reference section once, so the terminal unstable labels
give a measurable projection onto that section. -/
theorem exists_lemma52_fakeCS_projection
    (hB : IsGoodBoxFamily C τ ε D γ l r ξ B) (hBb : IsGoodBoxFamily C τ ε D γ lb rb ξb Bb)
    (x₀ : M) {Good R : Set M} (hGood : MeasurableSet Good) (hR : MeasurableSet R) (hRG : R ⊆ Good)
    (hGU : Good ⊆ B.pullbackSet C Bb ξ r ξb rb n j Ij)
    (hCross : ∀ x ∈ Good, ∃! y, y ∈ R ∧ y ∈ B.fakeCSLeaf C Bb ξ r ξb rb n j Ij x) :
    ∃ π : M → M, Measurable π ∧ EqOn π id R ∧
      ∀ x ∈ Good, π x ∈ R ∧ π x ∈ B.fakeCSLeaf C Bb ξ r ξb rb n j Ij x := by
  classical
  let U := B.pullbackSet C Bb ξ r ξb rb n j Ij
  have hU : IsOpen U := (isOpen_box_of_goodFamily hB j).inter
    ((isOpen_iUnion fun i => isOpen_iUnion fun _ : i ∈ Ij => isOpen_box_of_goodFamily hBb i).preimage
      (T.continuous.iterate n))
  let ι := (connectedComponentIn U '' Good : Set (Set M))
  let : Countable ι := (countable_good_components hU hGU).to_subtype
  have hRep (k : ι) : ∃ x ∈ Good, connectedComponentIn U x = k.1 := k.2
  choose x hx hCC using hRep
  have hTerm (k : ι) : ∃ i ∈ Ij, (⇑T)^[n] (x k) ∈ Bb.box C ξb rb i := by
    obtain ⟨i, hi, hx⟩ := mem_iUnion₂.mp (hGU (hx k)).2
    exact ⟨i, hi, hx⟩
  choose i hi hxi using hTerm
  let V (k : ι) := connectedComponentIn U (x k)
  let read (k : ι) (y : M) : Eu du := ((C.chart (Bb.z (i k))).symm ((⇑T)^[n] y)).1
  have hMaps (k : ι) : MapsTo ((⇑T)^[n]) (V k) (Bb.box C ξb rb (i k)) :=
    component_mapsTo_box hBb (hGU (hx k)) (hxi k)
  have hTarget (k : ι) : Bb.box C ξb rb (i k) ⊆ (C.chart (Bb.z (i k))).target := by
    rintro _ ⟨p, hp, rfl⟩
    exact (C.chart (Bb.z (i k))).map_source
      (C.ball_subset_source _ (hBb.center_mem (i k)).1 (hBb.hat_subset _ hp))
  have hOpen (k : ι) : IsOpen (V k) := hU.connectedComponentIn
  have hCont (k : ι) : ContinuousOn (read k) (V k) :=
    continuous_fst.comp_continuousOn ((C.chart (Bb.z (i k))).continuousOn_symm.comp
      (T.continuous.iterate n).continuousOn ((hMaps k).mono_right (hTarget k)))
  let label (k : ι) := (V k).piecewise (read k) (fun _ => 0)
  have hLabel (k : ι) : Measurable (label k) :=
    (hCont k).measurable_piecewise continuousOn_const (hOpen k).measurableSet
  have hEq (k : ι) (z y : M) (hz : z ∈ V k) :
      y ∈ B.fakeCSLeaf C Bb ξ r ξb rb n j Ij z ↔ y ∈ V k ∧ label k z = label k y := by
    rw [fakeCSLeaf_eq_component_inter_preimage_vertLeaf hBb (hi k) (hMaps k hz),
      ← connectedComponentIn_eq hz]
    constructor
    · rintro ⟨hy, hVert⟩
      refine ⟨hy, ?_⟩
      rw [show label k z = read k z from piecewise_eq_of_mem _ _ _ hz,
        show label k y = read k y from piecewise_eq_of_mem _ _ _ hy]
      exact hVert.2.2.symm
    · rintro ⟨hy, heq⟩
      rw [show label k z = read k z from piecewise_eq_of_mem _ _ _ hz,
        show label k y = read k y from piecewise_eq_of_mem _ _ _ hy] at heq
      exact ⟨hy, hMaps k hz, hMaps k hy, heq.symm⟩
  have hCover (z : M) (hz : z ∈ Good) : ∃ k, z ∈ V k := by
    let k : ι := ⟨connectedComponentIn U z, mem_image_of_mem _ hz⟩
    refine ⟨k, ?_⟩
    change z ∈ connectedComponentIn U (x k)
    rw [hCC k]
    exact mem_connectedComponentIn (hGU hz)
  have hUnique (z : M) (hz : z ∈ Good) :
      ∃! y, y ∈ R ∧ ∃ k, z ∈ V k ∧ y ∈ V k ∧ label k z = label k y := by
    obtain ⟨k, hk⟩ := hCover z hz
    obtain ⟨y, hy, hY⟩ := hCross z hz
    exact ⟨y, ⟨hy.1, k, hk, (hEq k z y hk).mp hy.2⟩, fun z' hz' => by
      obtain ⟨hR, a, ha, hRest⟩ := hz'
      exact hY _ ⟨hR, (hEq a z z' ha).mpr hRest⟩⟩
  obtain ⟨π, hπ, hπR, hπG⟩ := exists_measurable_projection_of_component_labels x₀ V label
    (fun k => (hOpen k).measurableSet) hLabel hGood hR hRG
    (fun z hz => let ⟨k, hk⟩ := hCover z hz; mem_iUnion.mpr ⟨k, hk⟩) hUnique
  refine ⟨π, hπ, hπR, fun z hz => ?_⟩
  obtain ⟨hR, k, hk, hky, heq⟩ := hπG z hz
  exact ⟨hR, (hEq k z (π z) hk).mpr ⟨hky, heq⟩⟩

/-- The horizontal section through the stable centre meets every complete
fake leaf once. Its projection moves points by at most the stable width in
the ambient metric, scaled by the chart Lipschitz bound. -/
theorem exists_lemma52_fakeCS_flat_projection_with_uniqueness
    (hB : IsGoodBoxFamily C τ ε D γ l r ξ B) (hBb : IsGoodBoxFamily C τ ε D γ lb rb ξb Bb)
    (hτ : 0 < τ) (hr : 0 < r) (x₀ : M) {Good : Set M}
    (hGood : MeasurableSet Good) (hGU : Good ⊆ B.pullbackSet C Bb ξ r ξb rb n j Ij)
    (hSat : ∀ x ∈ Good, connectedComponentIn (B.pullbackSet C Bb ξ r ξb rb n j Ij) x ⊆ Good)
    (hF1 : ∀ x ∈ Good, IsMostlyVertical γ 1 (B.c j) ξ r
      ((C.chart (B.z j)).symm '' B.fakeCSLeaf C Bb ξ r ξb rb n j Ij x)) :
    let R := Good ∩ (C.chart (B.z j)) '' (chartCube (B.c j).1 ξ ×ˢ {(B.c j).2})
    MeasurableSet R ∧
      (∀ x ∈ Good, ∃! y, y ∈ R ∧ y ∈ B.fakeCSLeaf C Bb ξ r ξb rb n j Ij x) ∧
      ∃ π : M → M, Measurable π ∧ EqOn π id R ∧
        ∀ x ∈ Good, π x ∈ R ∧ π x ∈ B.fakeCSLeaf C Bb ξ r ξb rb n j Ij x ∧ dist x (π x) ≤ 2 * τ⁻¹ * r := by
  let e := C.chart (B.z j)
  let U := B.pullbackSet C Bb ξ r ξb rb n j Ij
  let L := B.fakeCSLeaf C Bb ξ r ξb rb n j Ij
  let V := chartCube (B.c j).1 ξ ×ˢ {(B.c j).2}
  let R := Good ∩ e '' V
  have hHat : V ⊆ B.hat ξ r j := by
    rintro p ⟨hp, hEq⟩
    exact ⟨hp, by rw [mem_singleton_iff.mp hEq]; exact mem_chartCube_self _ hr⟩
  have hSrc : B.hat ξ r j ⊆ e.source := (hB.hat_subset j).trans (C.ball_subset_source _ (hB.center_mem j).1)
  have hTarget : B.box C ξ r j ⊆ e.target :=
    fun _ ⟨q, hq, hEq⟩ => hEq ▸ e.map_source (hSrc hq)
  have hR : MeasurableSet R := hGood.inter
    (((isOpen_chartCube _ _).measurableSet.prod (measurableSet_singleton _)).image_of_continuousOn_injOn
      (e.continuousOn.mono (hHat.trans hSrc)) (e.injOn.mono (hHat.trans hSrc)))
  have hCross (x : M) (hx : x ∈ Good) : ∃! y, y ∈ R ∧ y ∈ L x := by
    obtain ⟨φ, hφ, hIn, hEq⟩ := hF1 x hx
    let p : Coord du ds := (φ (B.c j).2, (B.c j).2)
    have hp : p ∈ vGraph (B.c j) r φ := ⟨mem_chartCube_self _ hr, rfl⟩
    have hp' : p ∈ e.symm '' L x := by rwa [hEq]
    obtain ⟨y, hy, hyRead⟩ := hp'
    have hyBox : y ∈ B.box C ξ r j := (connectedComponentIn_subset U x hy.1).1
    have hyEq : e p = y := by rw [← hyRead]; exact e.right_inv (hTarget hyBox)
    have hyR : y ∈ R := ⟨hSat x hx hy.1, p, ⟨hIn _ hp.1, rfl⟩, hyEq⟩
    refine ⟨y, ⟨hyR, hy⟩, fun z hz => ?_⟩
    obtain ⟨q, hq, hqz⟩ := hz.1.2
    have hzV : e.symm z ∈ vGraph (B.c j) r φ := by
      rw [← hEq]
      exact mem_image_of_mem _ hz.2
    rw [← hqz, e.left_inv (hSrc (hHat hq))] at hzV
    have hqp : q = p := Prod.ext (hzV.2.trans (congrArg φ (mem_singleton_iff.mp hq.2))) hq.2
    exact hqz.symm.trans ((congrArg e hqp).trans hyEq)
  obtain ⟨π, hπ, hπR, hπG⟩ :=
    exists_lemma52_fakeCS_projection hB hBb x₀ hGood hR inter_subset_left hGU hCross
  refine ⟨hR, hCross, π, hπ, hπR, fun x hx => ?_⟩
  obtain ⟨hπR, hπL⟩ := hπG x hx
  refine ⟨hπR, hπL, ?_⟩
  obtain ⟨φ, hφ, hIn, hEq⟩ := hF1 x hx
  have hxL : x ∈ L x := by
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hGU hx).2
    exact ⟨mem_connectedComponentIn (hGU hx), mem_iUnion₂.mpr ⟨i, hi, hxi, hxi, rfl⟩⟩
  have hxV := mem_image_of_mem e.symm hxL
  have hπV := mem_image_of_mem e.symm hπL
  rw [hEq] at hxV hπV
  have hLip : LipschitzWith 1 φ := lipschitzWith_of_nnNorm_fderiv_le
    (hφ.1.differentiable one_ne_zero) (fun p => NNReal.coe_le_coe.mp (hφ.2.1 p))
  have hxBox := (hGU hx).1
  have hπBox := (connectedComponentIn_subset U x hπL.1).1
  have hDist := dist_image_verticalGraph_in_chartCubes_le e φ hLip (B.c j) hr
    (inv_nonneg.mpr hτ.le)
    (fun u hu v hv => (C.dist_chart_le _ (hB.center_mem j).1 _ (hB.hat_subset j hu)
      _ (hB.hat_subset j hv)).trans (mul_le_mul_of_nonneg_right (inv_anti₀ hτ (hB.center_mem j).2) dist_nonneg))
    (symm_mem_hat_of_mem_box hB hxBox) (symm_mem_hat_of_mem_box hB hπBox) hxV.2 hπV.2
  rwa [e.right_inv (hTarget hxBox), e.right_inv (hTarget hπBox)] at hDist

theorem exists_lemma52_fakeCS_flat_projection
    (hB : IsGoodBoxFamily C τ ε D γ l r ξ B) (hBb : IsGoodBoxFamily C τ ε D γ lb rb ξb Bb)
    (hτ : 0 < τ) (hr : 0 < r) (x₀ : M) {Good : Set M}
    (hGood : MeasurableSet Good) (hGU : Good ⊆ B.pullbackSet C Bb ξ r ξb rb n j Ij)
    (hSat : ∀ x ∈ Good, connectedComponentIn (B.pullbackSet C Bb ξ r ξb rb n j Ij) x ⊆ Good)
    (hF1 : ∀ x ∈ Good, IsMostlyVertical γ 1 (B.c j) ξ r
      ((C.chart (B.z j)).symm '' B.fakeCSLeaf C Bb ξ r ξb rb n j Ij x)) :
    let R := Good ∩ (C.chart (B.z j)) '' (chartCube (B.c j).1 ξ ×ˢ {(B.c j).2})
    MeasurableSet R ∧ ∃ π : M → M, Measurable π ∧ EqOn π id R ∧
      ∀ x ∈ Good, π x ∈ R ∧ π x ∈ B.fakeCSLeaf C Bb ξ r ξb rb n j Ij x ∧ dist x (π x) ≤ 2 * τ⁻¹ * r := by
  obtain ⟨hR, _, hProjection⟩ :=
    exists_lemma52_fakeCS_flat_projection_with_uniqueness hB hBb hτ hr x₀ hGood hGU hSat hF1
  exact ⟨hR, hProjection⟩

end RenormalisationCLT.Pesin.Maldonado
