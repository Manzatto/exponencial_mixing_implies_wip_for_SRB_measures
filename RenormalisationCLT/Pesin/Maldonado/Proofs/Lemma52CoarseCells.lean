import RenormalisationCLT.Pesin.Maldonado.Proofs.Lemma52ReferenceCoverage
import RenormalisationCLT.Pesin.Maldonado.Proofs.FakeCSPullbackSaturation

/-! Construct the refined saturated target family in one intermediate box. -/

open Set Filter Metric MeasureTheory TopologicalSpace
open scoped ENNReal NNReal

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado

open BoxFamily

variable {M : Type*} [MetricSpace M] [MeasurableSpace M] [BorelSpace M] [StandardBorelSpace M]
  [LocallyConnectedSpace M] [SeparableSpace M] [CompactSpace M]
  {T : M ≃ₜ M} {μ : Measure M} [IsFiniteMeasure μ] {du ds : ℕ} {lam δ : ℝ}
  {C : LyapunovCharts T μ lam δ du ds} {B Bb : BoxFamily M du ds}
  {τ ε D γ ξ r l ξb rb lb : ℝ} {n : ℕ} {j : Fin B.N} {Ij : Finset (Fin Bb.N)}

set_option maxHeartbeats 700000 in
/-- Refine the flat reference section into equal-mass cells, saturate them
along the fake leaves and control the discarded mass and all the orbit
diameters simultaneously. -/
theorem exists_lemma52_coarse_refined_cells
    (hB : IsGoodBoxFamily C τ ε D γ l r ξ B) (hBb : IsGoodBoxFamily C τ ε D γ lb rb ξb Bb)
    (hτ : 0 < τ) (hr : 0 < r) (hξ : 0 < ξ) (hdu : 0 < du)
    {K : ℝ≥0} (hT : LipschitzWith K T) (hK : 1 ≤ K) (hδ : δ ≤ Real.log K)
    (hWidth : (2 * τ⁻¹ * r) * Real.exp (2 * Real.sqrt δ * n) ≤ Real.exp (-(δ * n)))
    {A₀ η θ : ℝ} (hA₀ : 0 ≤ A₀) (hη : 0 ≤ η) (hε : 0 ≤ ε) (hθ : 0 < θ) (hθ₁ : θ ≤ 1)
    (P : PlaqueDisintegration C B ξ r l τ) (hP8 : P8On P γ A₀ η ε (du + ds))
    {Good : Set M} (hGood : IsOpen Good) (hGoodNe : Good.Nonempty)
    (hGU : Good ⊆ B.pullbackSet C Bb ξ r ξb rb n j Ij)
    (hSat : ∀ x ∈ Good, connectedComponentIn (B.pullbackSet C Bb ξ r ξb rb n j Ij) x ⊆ Good)
    (hF1 : ∀ x ∈ Good, IsMostlyVertical γ 1 (B.c j) ξ r
      ((C.chart (B.z j)).symm '' B.fakeCSLeaf C Bb ξ r ξb rb n j Ij x))
    (hF2 : HolonomyJacBoundOn (B.inChart C j ((B.fakeCSLeaf C Bb ξ r ξb rb n j Ij) '' Good))
      A₀ η (B.c j) ξ r)
    (hF3 : ∀ x ∈ Good, ∀ y ∈ B.fakeCSLeaf C Bb ξ r ξb rb n j Ij x,
      ∀ z ∈ B.fakeCSLeaf C Bb ξ r ξb rb n j Ij x, ∀ k ≤ n,
        dist ((⇑T)^[k] y) ((⇑T)^[k] z) ≤ τ⁻¹ ^ 2 * Real.exp (2 * Real.sqrt δ * k) * dist y z)
    (hAmbient : ∀ S : Set M, MeasurableSet S → S ⊆ B.box C ξ r j →
      ApproxMul (1 + η) (μH[((du + ds : ℕ) : ℝ)] S / μH[((du + ds : ℕ) : ℝ)] (B.box C ξ r j))
        (volume ((C.chart (B.z j)).symm '' S) / volume (B.hat ξ r j))) :
    ∃ (N : ℕ) (Cell : Fin N → Set M), (∀ v, MeasurableSet (Cell v)) ∧ Pairwise (Function.onFun Disjoint Cell) ∧
      (∀ v, Cell v ⊆ Good ∧ ∃ 𝓛' ⊆ (B.fakeCSLeaf C Bb ξ r ξb rb n j Ij '' Good : Set (Set M)),
        Cell v = ⋃₀ 𝓛') ∧
      μ.real ((Good \ ⋃ v, Cell v) ∩ B.plaqueUnion C ξ r l τ j) ≤
        ((1 + ε) ^ 2 * (1 + η) ^ 2 * θ) * μ.real (B.plaqueUnion C ξ r l τ j) ∧
      (∀ v, ∀ x ∈ Cell v, ∀ y ∈ Cell v, ∀ k ≤ n,
        dist ((⇑T)^[k] x) ((⇑T)^[k] y) ≤ (2 * τ⁻¹ ^ 2 + 1) * Real.exp (-(δ * n))) ∧
      (letI := P.mΞ; ∀ v, ∀ᵐ w ∂P.quotient, P.boxIndex w = j →
        ApproxMul (1 + ε) (P.kernel w (Cell v))
          (μ (Cell v ∩ B.plaqueUnion C ξ r l τ j) / μ (B.plaqueUnion C ξ r l τ j))) := by
  classical
  let e := C.chart (B.z j)
  let f (a : Eu du) := e (a, (B.c j).2)
  let U := chartCube (B.c j).1 ξ
  let R := Good ∩ e '' (U ×ˢ {(B.c j).2})
  let L := B.fakeCSLeaf C Bb ξ r ξb rb n j Ij
  let 𝓛 := L '' Good
  obtain ⟨x₀, hx₀⟩ := hGoodNe
  obtain ⟨hR, hUnique, π, hπ, hπR, hπG⟩ :=
    exists_lemma52_fakeCS_flat_projection_with_uniqueness hB hBb hτ hr x₀ hGood.measurableSet hGU hSat hF1
  have hRNe : R.Nonempty := ⟨π x₀, (hπG x₀ hx₀).1⟩
  obtain ⟨κ, hκ, hNull, hκR, hRef⟩ :=
    exists_lemma52_flat_reference_measure hB hdu hξ hr j x₀ hGood hRNe
  let : IsFiniteMeasure κ := hκ
  let : NullSingletonClass κ := hNull
  have hSelf (x : M) (hx : x ∈ Good) : x ∈ L x := by
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hGU hx).2
    exact ⟨mem_connectedComponentIn (hGU hx), mem_iUnion₂.mpr ⟨i, hi, hxi, hxi, rfl⟩⟩
  have hAnchor (x : M) (hx : x ∈ Good) := (hπG x hx).2.2
  have hOrbit (x : M) (hx : x ∈ Good) (k : ℕ) (hk : k ≤ n) :
      dist ((⇑T)^[k] x) ((⇑T)^[k] (π x)) ≤ τ⁻¹ ^ 2 * Real.exp (2 * Real.sqrt δ * k) * dist x (π x) :=
    hF3 x hx x (hSelf x hx) _ (hπG x hx).2.1 k hk
  obtain ⟨N, A, Cell, m, hm, hA, hAR, hAm, hCover, hCell, hCellR, hCellM, hCellD, hSharp⟩ :=
    exists_refined_sat_cells_with_sharp_bound κ hT hK hδ hθ hθ₁ n hWidth hGood.measurableSet hR
      isClosed_closure.isCompact hκR inter_subset_left π hπ hπR hAnchor hOrbit
  have hLeaves (W : Set M) (hW : W ∈ 𝓛) : W ⊆ B.box C ξ r j ∧
      IsMostlyVertical γ 1 (B.c j) ξ r (e.symm '' W) := by
    obtain ⟨z, hz, rfl⟩ := hW
    exact ⟨fun _ hy => (connectedComponentIn_subset _ _ hy.1).1, hF1 z hz⟩
  have hFamD : 𝓛.PairwiseDisjoint id := fakeCSLeaves_pairwiseDisjoint hBb hGU
  have hSame (W : Set M) (hW : W ∈ 𝓛) (x : M) (hx : x ∈ W) (y : M) (hy : y ∈ W) : π x = π y := by
    obtain ⟨z, hz, rfl⟩ := hW
    have hEq (v : M) (hv : v ∈ L z) : L v = L z := by
      have hvGood := hSat z hz hv.1
      by_contra hne
      exact (Set.disjoint_left.mp (hFamD (mem_image_of_mem _ hvGood) (mem_image_of_mem _ hz) hne))
        (hSelf v hvGood) hv
    obtain ⟨hxR, hxL, _⟩ := hπG x (hSat z hz hx.1)
    obtain ⟨hyR, hyL, _⟩ := hπG y (hSat z hz hy.1)
    change π x ∈ L x at hxL
    change π y ∈ L y at hyL
    rw [hEq x hx] at hxL
    rw [hEq y hy] at hyL
    exact (hUnique z hz).unique ⟨hxR, hxL⟩ ⟨hyR, hyL⟩
  have hSUnion := (fakeCS_saturated_pullbacks hBb hGU hSat).1
  have hSatCell (v : Fin N) : ∃ 𝓛' ⊆ 𝓛, Cell v = ⋃₀ 𝓛' := by
    rw [hCell v, hSUnion]
    exact exists_sUnion_of_saturated_preimage π (A v) 𝓛 hSame
  have hCSub (v : Fin N) : Cell v ⊆ Good := by rw [hCell v]; exact inter_subset_left
  have hP8Cell (v : Fin N) := hP8 j 𝓛 hLeaves hFamD hF2 (Cell v)
    ((hCSub v).trans (hGU.trans inter_subset_left)) (hCellM v) (hSatCell v)
  refine ⟨N, Cell, hCellM, hCellD, fun v => ⟨hCSub v, hSatCell v⟩, ?_, hSharp,
    fun v => (hP8Cell v).mono (fun _ h hw => ⟨(h hw).1.2, (h hw).1.1⟩)⟩
  let Bad := Good \ ⋃ v, Cell v
  let RefBad := R \ ⋃ v, A v
  have hBadEq : Bad = Good ∩ π ⁻¹' RefBad := by
    ext x
    constructor
    · intro hx
      refine ⟨hx.1, (hπG x hx.1).1, fun h => hx.2 ?_⟩
      obtain ⟨v, hv⟩ := mem_iUnion.mp h
      exact mem_iUnion.mpr ⟨v, by rw [hCell v]; exact ⟨hx.1, hv⟩⟩
    · intro hx
      refine ⟨hx.1, fun hy => hx.2.2 ?_⟩
      obtain ⟨v, hv⟩ := mem_iUnion.mp hy
      rw [hCell v] at hv
      exact mem_iUnion.mpr ⟨v, hv.2⟩
  have hBadMeas : MeasurableSet Bad := hGood.measurableSet.diff (MeasurableSet.iUnion hCellM)
  have hBadBox : Bad ⊆ B.box C ξ r j := sdiff_subset.trans (hGU.trans inter_subset_left)
  have hBadSat : ∃ 𝓛' ⊆ 𝓛, Bad = ⋃₀ 𝓛' := by
    rw [hBadEq, hSUnion]
    exact exists_sUnion_of_saturated_preimage π RefBad 𝓛 hSame
  have hRefBadM : MeasurableSet RefBad := hR.diff (MeasurableSet.iUnion hA)
  have hLoss : κ RefBad ≤ ENNReal.ofReal θ * κ R := by
    rw [measure_sdiff (iUnion_subset hAR) (MeasurableSet.iUnion hA).nullMeasurableSet (measure_ne_top κ _)]
    apply tsub_le_iff_right.mpr
    calc
      κ R = (ENNReal.ofReal θ + ENNReal.ofReal (1 - θ)) * κ R := by
        rw [← ENNReal.ofReal_add hθ.le (sub_nonneg.mpr hθ₁), add_sub_cancel, ENNReal.ofReal_one, one_mul]
      _ ≤ _ := by rw [add_mul]; exact add_le_add le_rfl hCover
  have hSrc : B.hat ξ r j ⊆ e.source := (hB.hat_subset j).trans (C.ball_subset_source _ (hB.center_mem j).1)
  have hSrc' (a : Eu du) (ha : a ∈ U) : (a, (B.c j).2) ∈ e.source :=
    hSrc ⟨ha, mem_chartCube_self _ hr⟩
  have hTarget : B.box C ξ r j ⊆ e.target := by
    rintro _ ⟨p, hp, rfl⟩
    exact e.map_source (hSrc hp)
  have hRefEq : {a | a ∈ U ∧ (a, (B.c j).2) ∈ e.symm '' Bad} = U ∩ f ⁻¹' (Good ∩ RefBad) := by
    ext a
    constructor
    · rintro ⟨ha, y, hy, hyEq⟩
      have hEq : f a = y := by
        change e (a, (B.c j).2) = y
        rw [← hyEq]
        exact e.right_inv (hTarget (hBadBox hy))
      have hyR : y ∈ R := ⟨hy.1, ⟨(a, (B.c j).2), ⟨ha, rfl⟩, hEq⟩⟩
      have hyRef : y ∈ RefBad := by
        have h := (hBadEq ▸ hy).2
        change π y ∈ RefBad at h
        rwa [hπR hyR] at h
      refine ⟨ha, ?_⟩
      rw [mem_preimage, hEq]
      exact ⟨hy.1, hyRef⟩
    · rintro ⟨ha, hfG, hfR⟩
      have hR' : f a ∈ R := hfR.1
      have hfBad : f a ∈ Bad := by
        rw [hBadEq]
        refine ⟨hfG, ?_⟩
        rw [mem_preimage, hπR hR']
        exact hfR
      exact ⟨ha, ⟨f a, hfBad, e.left_inv (hSrc' a ha)⟩⟩
  have hRefLoss : volume {a | a ∈ U ∧ (a, (B.c j).2) ∈ e.symm '' Bad} ≤ ENNReal.ofReal θ * volume U := by
    rw [hRefEq, ← hRef RefBad hRefBadM]
    refine hLoss.trans (mul_le_mul_of_nonneg_left ?_ bot_le)
    rw [hRef R hR]
    exact measure_mono inter_subset_left
  exact measureReal_saturated_loss_le_of_reference hB hr hA₀ hη hε hθ.le P hP8 j 𝓛 hLeaves hFamD hF2
    Bad hBadMeas hBadBox hBadSat (hAmbient Bad hBadMeas hBadBox) hRefLoss

end RenormalisationCLT.Pesin.Maldonado
