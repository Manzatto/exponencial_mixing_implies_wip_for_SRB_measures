import RenormalisationCLT.Pesin.Maldonado.FakeCSData

/-! Measure and topology of the components used in Proposition 4.1. -/

open Set Filter Topology MeasureTheory Metric
open scoped ENNReal

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado

namespace BoxFamily

variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {du ds : ℕ}
  {T : M ≃ₜ M} {μ : Measure M} {lam δ : ℝ}
  {C : LyapunovCharts T μ lam δ du ds} {τ ε D γ l r ξ : ℝ}
  {B : BoxFamily M du ds}

/-- The part of the box whose chart coordinates have distance at least `l` from its frontier. -/
def coreBox (B : BoxFamily M du ds) (C : LyapunovCharts T μ lam δ du ds)
    (ξ r l : ℝ) (i : Fin B.N) : Set M :=
  C.chart (B.z i) '' (B.hat ξ r i \ boundaryLayer (B.hat ξ r i) l)

theorem coreBox_subset_box (i : Fin B.N) : B.coreBox C ξ r l i ⊆ B.box C ξ r i :=
  image_mono sdiff_subset

theorem isOpen_box_of_goodFamily (hB : IsGoodBoxFamily C τ ε D γ l r ξ B) (i : Fin B.N) :
    IsOpen (B.box C ξ r i) := by
  apply (C.chart (B.z i)).isOpen_image_of_subset_source
  · exact (isOpen_chartCube _ _).prod (isOpen_chartCube _ _)
  · exact (hB.hat_subset i).trans (C.ball_subset_source _ (hB.center_mem i).1)

theorem measurableSet_coreBox [BorelSpace M] (hB : IsGoodBoxFamily C τ ε D γ l r ξ B)
    (i : Fin B.N) : MeasurableSet (B.coreBox C ξ r l i) := by
  let e := C.chart (B.z i)
  let S := B.hat ξ r i \ boundaryLayer (B.hat ξ r i) l
  have hS : S ⊆ e.source :=
    sdiff_subset.trans ((hB.hat_subset i).trans (C.ball_subset_source _ (hB.center_mem i).1))
  have hhat : IsOpen (B.hat ξ r i) :=
    (isOpen_chartCube _ _).prod (isOpen_chartCube _ _)
  have hbd : IsOpen (boundaryLayer (B.hat ξ r i) l) :=
    isOpen_lt (continuous_infDist_pt _) continuous_const
  have hm : MeasurableSet S := hhat.measurableSet.diff hbd.measurableSet
  change MeasurableSet (e '' S)
  rw [e.image_eq_target_inter_inv_preimage hS]
  let f : e.target → Coord du ds := fun y => e.symm y
  have hc : Continuous f :=
    continuousOn_iff_continuous_domRestrict.mp e.continuousOn_symm
  have hEq : (Subtype.val '' (f ⁻¹' S)) = e.target ∩ e.symm ⁻¹' S := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z.property, hz⟩
    · rintro ⟨hy, hy'⟩
      exact ⟨⟨y, hy⟩, hy', rfl⟩
  rw [← hEq]
  exact (MeasurableEmbedding.subtype_coe e.open_target.measurableSet).measurableSet_image.mpr
    (hm.preimage hc.measurable)

theorem measure_box_sdiff_coreBox_le (hB : IsGoodBoxFamily C τ ε D γ l r ξ B)
    (i : Fin B.N) :
    μ (B.box C ξ r i \ B.coreBox C ξ r l i) ≤ ENNReal.ofReal ε * μ (B.box C ξ r i) := by
  refine (measure_mono ?_).trans (hB.boundary i)
  rintro y ⟨⟨p, hp, rfl⟩, hy⟩
  exact ⟨p, by
    by_contra hb
    exact hy ⟨p, ⟨hp, hb⟩, rfl⟩, rfl⟩

/-- A component of the pullback that meets one terminal box stays in that terminal box.
This identifies the vertical leaf used in the pullback at every point of the component. -/
theorem component_mapsTo_box {Bb : BoxFamily M du ds} {ξb rb lb : ℝ}
    (hBb : IsGoodBoxFamily C τ ε D γ lb rb ξb Bb) {n : ℕ} {j : Fin B.N}
    {Ij : Finset (Fin Bb.N)} {x : M} (hx : x ∈ B.pullbackSet C Bb ξ r ξb rb n j Ij)
    {i : Fin Bb.N} (hxi : (⇑T)^[n] x ∈ Bb.box C ξb rb i) :
    MapsTo ((⇑T)^[n]) (connectedComponentIn (B.pullbackSet C Bb ξ r ξb rb n j Ij) x)
      (Bb.box C ξb rb i) := by
  classical
  let U := B.pullbackSet C Bb ξ r ξb rb n j Ij
  let f : M → M := (⇑T)^[n]
  let V := ⋃ p ∈ Ij.erase i, Bb.box C ξb rb p
  have hV : IsOpen V := isOpen_iUnion fun p =>
    isOpen_iUnion fun _ => isOpen_box_of_goodFamily hBb p
  have hDisj : Disjoint (Bb.box C ξb rb i) V := by
    rw [Set.disjoint_iUnion_right]
    intro p
    rw [Set.disjoint_iUnion_right]
    intro hp
    exact hBb.disjoint (Finset.ne_of_mem_erase hp).symm
  have hSub : f '' connectedComponentIn U x ⊆ Bb.box C ξb rb i ∪ V := by
    rintro _ ⟨y, hy, rfl⟩
    have hyU := connectedComponentIn_subset U x hy
    rcases mem_iUnion₂.mp hyU.2 with ⟨p, hp, hyp⟩
    by_cases hpi : p = i
    · exact Or.inl (hpi ▸ hyp)
    · exact Or.inr (mem_iUnion₂.mpr ⟨p, Finset.mem_erase.mpr ⟨hpi, hp⟩, hyp⟩)
  have hMeet : (f '' connectedComponentIn U x ∩ Bb.box C ξb rb i).Nonempty :=
    ⟨f x, mem_image_of_mem f (mem_connectedComponentIn hx), hxi⟩
  have hc : IsPreconnected (f '' connectedComponentIn U x) :=
    isPreconnected_connectedComponentIn.image f (T.continuous.iterate n).continuousOn
  exact mapsTo_iff_image_subset.mpr
    (IsPreconnected.subset_left_of_subset_union
      (isOpen_box_of_goodFamily hBb i) hV hDisj hSub hMeet hc)

theorem fakeCSLeaf_eq_component_inter_preimage_vertLeaf {Bb : BoxFamily M du ds} {ξb rb lb : ℝ}
    (hBb : IsGoodBoxFamily C τ ε D γ lb rb ξb Bb) {n : ℕ} {j : Fin B.N}
    {Ij : Finset (Fin Bb.N)} {x : M} {i : Fin Bb.N} (hi : i ∈ Ij)
    (hxi : (⇑T)^[n] x ∈ Bb.box C ξb rb i) :
    B.fakeCSLeaf C Bb ξ r ξb rb n j Ij x =
      connectedComponentIn (B.pullbackSet C Bb ξ r ξb rb n j Ij) x ∩
        (⇑T)^[n] ⁻¹' (Bb.vertLeaf C ξb rb i ((⇑T)^[n] x)) := by
  ext y
  refine ⟨?_, fun ⟨hy, hL⟩ => ⟨hy, mem_iUnion₂.mpr ⟨i, hi, hL⟩⟩⟩
  rintro ⟨hy, hL⟩
  rcases mem_iUnion₂.mp hL with ⟨p, hp, hL⟩
  have heq : p = i := by
    by_contra hne
    exact Set.disjoint_left.mp (hBb.disjoint hne) hL.1 hxi
  exact ⟨hy, heq ▸ hL⟩

/-- The loss from restricting all the boxes to a prescribed subset is bounded by
the initial uncovered mass and the sum of the local losses. -/
theorem measureReal_compl_biUnion_le [IsProbabilityMeasure μ]
    (hB : IsGoodBoxFamily C τ ε D γ l r ξ B) (hε : 0 ≤ ε) (V : Fin B.N → Set M)
    (hLoss : ∀ i, μ (B.box C ξ r i \ V i) ≤ ENNReal.ofReal ε * μ (B.box C ξ r i)) :
    μ.real (⋃ i, V i)ᶜ ≤ 2 * ε := by
  let U := ⋃ i, B.box C ξ r i
  have hUm : MeasurableSet U := MeasurableSet.iUnion hB.measurableSet_box
  have hsum : μ.real U = ∑ i, μ.real (B.box C ξ r i) := by
    simpa only [U, Finset.mem_univ, iUnion_true] using
      (measureReal_biUnion_finset (μ := μ) (s := Finset.univ) (f := B.box C ξ r)
        (fun _ _ _ _ hij => hB.disjoint hij) (fun i _ => hB.measurableSet_box i))
  have hu : 1 - ε ≤ μ.real U := by
    have hcov : ENNReal.ofReal (1 - ε) < μ U := by
      rw [show U = ⋃ i ∈ (Finset.univ : Finset (Fin B.N)), B.box C ξ r i by simp [U],
        measure_biUnion_finset (fun _ _ _ _ hij => hB.disjoint hij) (fun i _ => hB.measurableSet_box i)]
      simpa using hB.cover
    exact (le_max_left (1 - ε) 0).trans (by
      simpa [Measure.real, ENNReal.toReal_ofReal'] using
        ENNReal.toReal_mono (measure_ne_top μ U) hcov.le)
  have hle : μ.real U ≤ 1 :=
    (measureReal_mono (subset_univ U)).trans_eq probReal_univ
  have hdiff : ∀ i, μ.real (B.box C ξ r i \ V i) ≤ ε * μ.real (B.box C ξ r i) := by
    intro i
    have htop : ENNReal.ofReal ε * μ (B.box C ξ r i) ≠ ∞ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ _)
    simpa [Measure.real, ENNReal.toReal_mul, ENNReal.toReal_ofReal hε]
      using ENNReal.toReal_mono htop (hLoss i)
  have hSub : (⋃ i, V i)ᶜ ⊆ Uᶜ ∪ ⋃ i, B.box C ξ r i \ V i := by
    intro x hx
    by_cases h : x ∈ U
    · obtain ⟨i, hi⟩ := mem_iUnion.mp h
      exact Or.inr (mem_iUnion.mpr ⟨i, hi, fun hvi => hx (mem_iUnion.mpr ⟨i, hvi⟩)⟩)
    · exact Or.inl h
  have hUC : μ.real Uᶜ ≤ ε := by
    rw [measureReal_compl hUm, probReal_univ]
    linarith
  have hbad : μ.real (⋃ i, B.box C ξ r i \ V i) ≤ ε := by
    apply (measureReal_iUnion_fintype_le _).trans
    calc
      _ ≤ ∑ i, ε * μ.real (B.box C ξ r i) := Finset.sum_le_sum fun i _ => hdiff i
      _ = ε * μ.real U := by rw [hsum, Finset.mul_sum]
      _ ≤ ε := by simpa using mul_le_mul_of_nonneg_left hle hε
  exact (measureReal_mono hSub).trans
    ((measureReal_union_le _ _).trans (by linarith))

theorem measureReal_compl_pesinSet_le [IsProbabilityMeasure μ]
    (hB : IsGoodBoxFamily C τ ε D γ l r ξ B) (hε : 0 ≤ ε) :
    μ.real (C.pesinSet τ)ᶜ ≤ 2 * ε := by
  let V (i : Fin B.N) := B.box C ξ r i ∩ C.pesinSet τ
  apply (measureReal_mono (compl_subset_compl.mpr (iUnion_subset fun i => inter_subset_right :
    (⋃ i, V i) ⊆ C.pesinSet τ))).trans
  refine measureReal_compl_biUnion_le hB hε V (fun i => ?_)
  rw [show B.box C ξ r i \ V i = B.box C ξ r i ∩ (C.pesinSet τ)ᶜ by ext; simp [V]]
  exact hB.pesin i

theorem measureReal_compl_union_coreBox_le [IsProbabilityMeasure μ]
    (hB : IsGoodBoxFamily C τ ε D γ l r ξ B) (hε : 0 ≤ ε) :
    μ.real (⋃ i, B.coreBox C ξ r l i)ᶜ ≤ 2 * ε :=
  measureReal_compl_biUnion_le hB hε _ (measure_box_sdiff_coreBox_le hB)

/-- The points unusable as references for a pulled-back component.
They are irregular initially or at time `n`, or enter none of the terminal box cores. -/
def badReferenceSet (B : BoxFamily M du ds) (C : LyapunovCharts T μ lam δ du ds)
    (τ ξ r l : ℝ) (n : ℕ) : Set M :=
  (C.pesinSet τ)ᶜ ∪ (⇑T)^[n] ⁻¹' ((C.pesinSet τ)ᶜ ∪ (⋃ i, B.coreBox C ξ r l i)ᶜ)

theorem measurableSet_badReferenceSet [BorelSpace M]
    (hB : IsGoodBoxFamily C τ ε D γ l r ξ B) (n : ℕ) :
    MeasurableSet (B.badReferenceSet C τ ξ r l n) :=
  (C.measurableSet_pesinSet τ).compl.union
    (((C.measurableSet_pesinSet τ).compl.union
      (MeasurableSet.iUnion (measurableSet_coreBox hB)).compl).preimage
        ((T.continuous.iterate n).measurable))

theorem measureReal_badReferenceSet_le [BorelSpace M] [IsProbabilityMeasure μ]
    (hB : IsGoodBoxFamily C τ ε D γ l r ξ B) (hε : 0 ≤ ε)
    (hT : MeasurePreserving T μ μ) (n : ℕ) :
    μ.real (B.badReferenceSet C τ ξ r l n) ≤ 6 * ε := by
  let K := (C.pesinSet τ)ᶜ
  let L := (⋃ i, B.coreBox C ξ r l i)ᶜ
  have hKL : MeasurableSet (K ∪ L) :=
    (C.measurableSet_pesinSet τ).compl.union (MeasurableSet.iUnion (measurableSet_coreBox hB)).compl
  have hInv : μ.real ((⇑T)^[n] ⁻¹' (K ∪ L)) = μ.real (K ∪ L) := by
    unfold Measure.real
    rw [(hT.iterate n).measure_preimage hKL.nullMeasurableSet]
  change μ.real (K ∪ (⇑T)^[n] ⁻¹' (K ∪ L)) ≤ _
  calc
    _ ≤ μ.real K + μ.real ((⇑T)^[n] ⁻¹' (K ∪ L)) := measureReal_union_le _ _
    _ ≤ μ.real K + (μ.real K + μ.real L) := by rw [hInv]; exact add_le_add le_rfl (measureReal_union_le _ _)
    _ ≤ _ := by
      linarith [measureReal_compl_pesinSet_le hB hε, measureReal_compl_union_coreBox_le hB hε]

private theorem measureReal_union_gt [IsProbabilityMeasure μ] (hB : IsGoodBoxFamily C τ ε D γ l r ξ B) :
    1 - ε < μ.real (⋃ i, B.box C ξ r i) := by
  have hEq : μ (⋃ i, B.box C ξ r i) = ∑ i, μ (B.box C ξ r i) := by
    simpa only [Finset.mem_univ, iUnion_true] using
      (measure_biUnion_finset (μ := μ) (s := Finset.univ) (f := B.box C ξ r)
        (fun _ _ _ _ hij => hB.disjoint hij) (fun i _ => hB.measurableSet_box i))
  refine (le_max_left (1 - ε) 0).trans_lt ?_
  have hCov : ENNReal.ofReal (1 - ε) < μ (⋃ i, B.box C ξ r i) := by
    rw [hEq]
    exact hB.cover
  have h := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top (measure_ne_top μ _)).2 hCov
  simpa only [Measure.real, ENNReal.toReal_ofReal'] using h

/-- Discard the initial boxes where the relative mass of an exceptional set is too large. -/
theorem exists_subfamily_of_small_exceptional_mass [IsProbabilityMeasure μ]
    (hB : IsGoodBoxFamily C τ ε D γ l r ξ B) {X : Set M} (hX : MeasurableSet X)
    {κ : ℝ} (hκ : 0 < κ) :
    ∃ J : Finset (Fin B.N),
      1 - ε - μ.real X / κ < μ.real (⋃ j ∈ J, B.box C ξ r j) ∧
        ∀ j ∈ J, μ.real (B.box C ξ r j ∩ X) ≤ κ * μ.real (B.box C ξ r j) := by
  classical
  let A := B.box C ξ r
  let J := Finset.univ.filter fun j => μ.real (A j ∩ X) ≤ κ * μ.real (A j)
  let K := Finset.univ.filter fun j => κ * μ.real (A j) < μ.real (A j ∩ X)
  have hsplit : (⋃ j, A j) ⊆ (⋃ j ∈ J, A j) ∪ ⋃ j ∈ K, A j := by
    intro x hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    by_cases hg : μ.real (A j ∩ X) ≤ κ * μ.real (A j)
    · exact Or.inl (mem_iUnion₂.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg⟩, hj⟩)
    · exact Or.inr (mem_iUnion₂.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_not_ge hg⟩, hj⟩)
  have hsum := measureReal_biUnion_finset (μ := μ) (s := K) (f := fun j => A j ∩ X)
    (fun i _ j _ hij => (hB.disjoint hij).mono inter_subset_left inter_subset_left)
    (fun j _ => (hB.measurableSet_box j).inter hX)
  have hK : μ.real (⋃ j ∈ K, A j) ≤ μ.real X / κ := by
    rw [le_div_iff₀ hκ]
    calc
      μ.real (⋃ j ∈ K, A j) * κ ≤ (∑ j ∈ K, μ.real (A j)) * κ :=
        mul_le_mul_of_nonneg_right (measureReal_biUnion_finset_le K A) hκ.le
      _ ≤ ∑ j ∈ K, μ.real (A j ∩ X) := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun j hj => by
          rw [mul_comm]
          exact (Finset.mem_filter.mp hj).2.le
      _ ≤ μ.real X := by
        rw [← hsum]
        exact measureReal_mono (iUnion₂_subset fun _ _ => inter_subset_right)
  have h := (measureReal_mono (μ := μ) hsplit).trans (measureReal_union_le _ _)
  have hcover := measureReal_union_gt hB
  refine ⟨J, ?_, fun j hj => (Finset.mem_filter.mp hj).2⟩
  change 1 - ε < μ.real (⋃ j, A j) at hcover
  change 1 - ε - μ.real X / κ < μ.real (⋃ j ∈ J, A j)
  linarith

set_option maxRecDepth 4096 in
/-- Select the initial boxes and the good pullback components in Proposition 4.1.
Each selected component has a reference point in the initial Pesin set that enters
the terminal Pesin set through a box core. The terminal selection can use all boxes
for these measure estimates. -/
theorem exists_fakeCS_goodComponents {e : ℝ} (he : 0 < e) (he' : e < 1 / 8)
    [BorelSpace M] [IsProbabilityMeasure μ]
    (hB : IsGoodBoxFamily C τ (e ^ 1000) D γ l r ξ B)
    {Bb : BoxFamily M du ds} {ξb rb lb : ℝ}
    (hBb : IsGoodBoxFamily C τ (e ^ 1000) D γ lb rb ξb Bb)
    (hT : MeasurePreserving T μ μ) (n : ℕ) :
    ∃ (J : Finset (Fin B.N)) (Good : Fin B.N → Set M),
      ENNReal.ofReal (1 - e ^ 80) < μ (⋃ j ∈ J, B.box C ξ r j) ∧
      ENNReal.ofReal (1 - e ^ 3) < μ (⋃ i, Bb.box C ξb rb i) ∧
      ∀ j ∈ J,
        let U := B.pullbackSet C Bb ξ r ξb rb n j Finset.univ
        Good j ⊆ U ∧
        (∀ x ∈ Good j, connectedComponentIn U x ⊆ Good j) ∧
        ENNReal.ofReal (1 - e ^ 2) * μ (B.box C ξ r j) ≤ μ (Good j) ∧
        ∀ x ∈ Good j, ∃ i : Fin Bb.N, ∃ w ∈ connectedComponentIn U x,
          w ∈ C.pesinSet τ ∧ (⇑T)^[n] w ∈ C.pesinSet τ ∧
          (⇑T)^[n] w ∈ Bb.coreBox C ξb rb lb i := by
  classical
  generalize hη : e ^ (1000 : ℕ) = η at hB hBb
  let X := Bb.badReferenceSet C τ ξb rb lb n
  let U (j : Fin B.N) := B.pullbackSet C Bb ξ r ξb rb n j Finset.univ
  let Good (j : Fin B.N) := ⋃ w ∈ B.box C ξ r j \ X, connectedComponentIn (U j) w
  have hη₀ : 0 ≤ η := hη ▸ pow_nonneg he.le 1000
  have hX : MeasurableSet X := measurableSet_badReferenceSet hBb n
  have hsmall : μ.real X ≤ 6 * η := measureReal_badReferenceSet_le hBb hη₀ hT n
  have he1 : e ≤ 1 := by linarith
  have hp : 0 < e ^ 2 := pow_pos he _
  obtain ⟨J, hJ, hJs⟩ :=
    exists_subfamily_of_small_exceptional_mass hB hX hp
  have href (w : M) (hw : w ∉ X) :
      w ∈ C.pesinSet τ ∧ (⇑T)^[n] w ∈ C.pesinSet τ ∧
        ∃ i, (⇑T)^[n] w ∈ Bb.coreBox C ξb rb lb i := by
    simpa [X, badReferenceSet] using hw
  have hwU (j : Fin B.N) {w : M} (hw : w ∈ B.box C ξ r j \ X) : w ∈ U j := by
    obtain ⟨i, hi⟩ := (href w hw.2).2.2
    exact ⟨hw.1, mem_iUnion₂.mpr ⟨i, Finset.mem_univ _, coreBox_subset_box i hi⟩⟩
  have hGood (j : Fin B.N) : B.box C ξ r j \ X ⊆ Good j := fun w hw =>
    mem_iUnion₂.mpr ⟨w, hw, mem_connectedComponentIn (hwU j hw)⟩
  have hnum : η + μ.real X / e ^ 2 < e ^ 80 := by
    rw [← hη] at hsmall ⊢
    have hd := div_le_div_of_nonneg_right hsmall hp.le
    have hpow : 6 * e ^ 1000 / e ^ 2 = 6 * e ^ 998 := by
      rw [show (1000 : ℕ) = 998 + 2 by decide, pow_add, ← mul_assoc, mul_div_cancel_right₀ _ hp.ne']
    rw [hpow] at hd
    have h1000 := pow_le_pow_of_le_one he.le he1 (show 81 ≤ 1000 by decide)
    have h998 := pow_le_pow_of_le_one he.le he1 (show 81 ≤ 998 by decide)
    calc
      e ^ 1000 + μ.real X / e ^ 2 ≤ e ^ 81 + 6 * e ^ 81 :=
        add_le_add h1000 (hd.trans (mul_le_mul_of_nonneg_left h998 (by norm_num)))
      _ = 7 * e ^ 81 := by rw [← one_add_mul]; norm_num
      _ = (7 * e) * e ^ 80 := by rw [pow_succ e 80, mul_comm (e ^ 80) e, ← mul_assoc]
      _ < 1 * e ^ 80 := mul_lt_mul_of_pos_right (by linarith) (pow_pos he _)
      _ = _ := one_mul _
  have he80 : 0 ≤ 1 - e ^ 80 := sub_nonneg.mpr (pow_le_one₀ he.le he1)
  have he3 : 0 ≤ 1 - e ^ 3 := sub_nonneg.mpr (pow_le_one₀ he.le he1)
  have he2 : 0 ≤ 1 - e ^ 2 := sub_nonneg.mpr (pow_le_one₀ he.le he1)
  refine ⟨J, Good, ?_, ?_, fun j hj => ?_⟩
  · rw [← ENNReal.ofReal_toReal (measure_ne_top μ (⋃ j ∈ J, B.box C ξ r j))]
    apply (ENNReal.ofReal_lt_ofReal_iff_of_nonneg he80).2
    change 1 - e ^ 80 < μ.real (⋃ j ∈ J, B.box C ξ r j)
    change 1 - η - μ.real X / e ^ 2 < μ.real (⋃ j ∈ J, B.box C ξ r j) at hJ
    have hLower : 1 - e ^ 80 < 1 - (η + μ.real X / e ^ 2) := sub_lt_sub_left hnum 1
    rw [sub_add_eq_sub_sub] at hLower
    exact hLower.trans hJ
  · rw [← ENNReal.ofReal_toReal (measure_ne_top μ (⋃ i, Bb.box C ξb rb i))]
    apply (ENNReal.ofReal_lt_ofReal_iff_of_nonneg he3).2
    have h := measureReal_union_gt hBb
    have hpow : η ≤ e ^ 3 := hη ▸ pow_le_pow_of_le_one he.le he1 (show 3 ≤ 1000 by decide)
    exact (sub_le_sub_left hpow 1).trans_lt h
  · refine ⟨iUnion₂_subset (fun _ _ => connectedComponentIn_subset _ _), ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨w, hw, hxw⟩ := mem_iUnion₂.mp hx
      change connectedComponentIn (U j) x ⊆ Good j
      rw [← connectedComponentIn_eq hxw]
      exact subset_iUnion₂_of_subset w hw Subset.rfl
    · have hdiff := measureReal_inter_add_sdiff (μ := μ) (s := B.box C ξ r j) hX
        (measure_ne_top μ (B.box C ξ r j))
      have hmass : (1 - e ^ 2) * μ.real (B.box C ξ r j) ≤ μ.real (Good j) := by
        have hmono := measureReal_mono (μ := μ) (hGood j) (measure_ne_top μ (Good j))
        change μ.real (B.box C ξ r j ∩ X) + μ.real (B.box C ξ r j \ X) =
          μ.real (B.box C ξ r j) at hdiff
        have hbound : μ.real (B.box C ξ r j ∩ X) ≤ e ^ 2 * μ.real (B.box C ξ r j) := hJs j hj
        nlinarith only [hmono, hdiff, hbound]
      calc
        _ = ENNReal.ofReal ((1 - e ^ 2) * μ.real (B.box C ξ r j)) := by
          rw [ENNReal.ofReal_mul he2, Measure.real, ENNReal.ofReal_toReal (measure_ne_top μ _)]
        _ ≤ ENNReal.ofReal (μ.real (Good j)) := ENNReal.ofReal_le_ofReal hmass
        _ = _ := ENNReal.ofReal_toReal (measure_ne_top μ _)
    · intro x hx
      obtain ⟨w, hw, hxw⟩ := mem_iUnion₂.mp hx
      obtain ⟨hP, hPT, i, hi⟩ := href w hw.2
      refine ⟨i, w, ?_, hP, hPT, hi⟩
      change w ∈ connectedComponentIn (U j) x
      rw [← connectedComponentIn_eq hxw]
      exact mem_connectedComponentIn (hwU j hw)

end BoxFamily
end RenormalisationCLT.Pesin.Maldonado
