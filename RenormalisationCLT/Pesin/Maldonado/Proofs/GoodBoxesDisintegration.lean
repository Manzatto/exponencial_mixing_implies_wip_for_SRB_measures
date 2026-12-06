import RenormalisationCLT.Pesin.Maldonado.Proofs.GoodBoxesIndex
import RenormalisationCLT.Pesin.PlaqueDisintegration

/-! Disintegration along the plaques of a disjoint family of good boxes. -/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal ProbabilityTheory

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado.BoxFamily

universe u

variable {M : Type u} [MetricSpace M] [MeasurableSpace M]
  {T : M ≃ₜ M} {μ : Measure M} {lam δ : ℝ} {du ds : ℕ}

/-- An indexed disintegration of the restriction of `μ` to the plaque union.
Each conditional is carried by its plaque for every index. -/
structure PlaqueDisintegration (C : LyapunovCharts T μ lam δ du ds) (B : BoxFamily M du ds)
    (ξ r l τ : ℝ) where
  Ξ : Type u
  mΞ : MeasurableSpace Ξ
  standardBorelSpace_Ξ : @StandardBorelSpace Ξ mΞ
  boxIndex : Ξ → Fin B.N
  measurable_boxIndex : @Measurable Ξ (Fin B.N) mΞ _ boxIndex
  label : Ξ → M
  measurable_label : @Measurable Ξ M mΞ _ label
  ctr : Ξ → M
  quotient : @Measure Ξ mΞ
  isFiniteMeasure_quotient : @IsFiniteMeasure Ξ mΞ quotient
  kernel : @Kernel Ξ M mΞ _
  isMarkovKernel_kernel : @IsMarkovKernel Ξ M mΞ _ kernel
  centers : ∀ a, ctr a ∈ B.plaqueCenters C ξ r l τ (boxIndex a) ∧
    label a ∈ B.csTransversal C ξ r (boxIndex a) ∩ B.plaqueOf C ξ r τ (boxIndex a) (ctr a)
  disjoint : Pairwise (Function.onFun Disjoint fun a => B.plaqueOf C ξ r τ (boxIndex a) (ctr a))
  support : ∀ a, ∀ᵐ y ∂(kernel a), y ∈ B.plaqueOf C ξ r τ (boxIndex a) (ctr a)
  exists_ambientIndex : Nonempty Ξ → ∃ index : M → Ξ, @Measurable M Ξ _ mΞ index ∧
    ∀ a, ∀ y ∈ B.plaqueOf C ξ r τ (boxIndex a) (ctr a), index y = a
  measurableSet_union : MeasurableSet (⋃ i, B.plaqueUnion C ξ r l τ i)
  carrier : Set M
  measurableSet_carrier : MeasurableSet carrier
  carrier_eq : carrier = ⋃ a, B.plaqueOf C ξ r τ (boxIndex a) (ctr a)
  carrier_subset : carrier ⊆ ⋃ i, B.plaqueUnion C ξ r l τ i
  carrier_conull : μ ((⋃ i, B.plaqueUnion C ξ r l τ i) \ carrier) = 0
  disintegration : ∀ A, MeasurableSet A → μ (A ∩ ⋃ i, B.plaqueUnion C ξ r l τ i) =
    @lintegral Ξ mΞ quotient (fun a => kernel a A)

private theorem box_inter_plaqueUnions
    {C : LyapunovCharts T μ lam δ du ds} {B : BoxFamily M du ds} {ξ r l τ : ℝ}
    (hDisj : Pairwise (Function.onFun Disjoint (B.box C ξ r))) (i : Fin B.N) :
    B.box C ξ r i ∩ (⋃ j, B.plaqueUnion C ξ r l τ j) = B.plaqueUnion C ξ r l τ i := by
  have hSub (j : Fin B.N) : B.plaqueUnion C ξ r l τ j ⊆ B.box C ξ r j :=
    iUnion₂_subset fun _ _ => iUnion_subset fun _ => inter_subset_right
  ext w
  constructor
  · rintro ⟨hw, h⟩
    obtain ⟨j, hj⟩ := mem_iUnion.mp h
    by_cases hji : j = i
    · exact hji ▸ hj
    · exact ((Set.disjoint_left.mp (hDisj hji)) (hSub j hj) hw).elim
  · intro hw
    exact ⟨hSub i hw, mem_iUnion.mpr ⟨i, hw⟩⟩

/-- The quotient mass of the labels of a box equals the mass of the
plaque union in that box. -/
theorem PlaqueDisintegration.quotient_boxIndex_eq
    {C : LyapunovCharts T μ lam δ du ds} {B : BoxFamily M du ds} {ξ r l τ : ℝ}
    (P : PlaqueDisintegration C B ξ r l τ)
    (hDisj : Pairwise (Function.onFun Disjoint (B.box C ξ r))) (i : Fin B.N)
    (hBox : MeasurableSet (B.box C ξ r i)) :
    P.quotient (P.boxIndex ⁻¹' {i}) = μ (B.plaqueUnion C ξ r l τ i) := by
  let : MeasurableSpace P.Ξ := P.mΞ
  let : IsMarkovKernel P.kernel := P.isMarkovKernel_kernel
  let J := P.boxIndex ⁻¹' {i}
  have hJ : MeasurableSet J := P.measurable_boxIndex (measurableSet_singleton _)
  have hEval (a : P.Ξ) : P.kernel a (B.box C ξ r i) = J.indicator (fun _ => 1) a := by
    by_cases hi : P.boxIndex a = i
    · have hA : B.box C ξ r i ∈ ae (P.kernel a) := (P.support a).mono fun _ hw => by
        rw [← hi]
        exact hw.2
      rw [(mem_ae_iff_prob_eq_one hBox).mp hA, indicator_of_mem (show a ∈ J from hi)]
    · have hA : (B.box C ξ r i)ᶜ ∈ ae (P.kernel a) := (P.support a).mono fun _ hw hy =>
        (Set.disjoint_left.mp (hDisj hi)) hw.2 hy
      have hz : P.kernel a (B.box C ξ r i) = 0 := by
        simpa only [compl_compl] using mem_ae_iff.mp hA
      rw [hz, indicator_of_notMem (show a ∉ J from hi)]
  rw [← box_inter_plaqueUnions hDisj i, P.disintegration _ hBox, lintegral_congr hEval]
  exact (lintegral_indicator_one (μ := P.quotient) hJ).symm

/-- Integrating the conditionals over the labels of a box computes the mass
of a measurable subset in its plaque union. -/
theorem PlaqueDisintegration.measure_inter_plaqueUnion_eq_lintegral
    {C : LyapunovCharts T μ lam δ du ds} {B : BoxFamily M du ds} {ξ r l τ : ℝ}
    (P : PlaqueDisintegration C B ξ r l τ)
    (hDisj : Pairwise (Function.onFun Disjoint (B.box C ξ r))) (i : Fin B.N)
    {A : Set M} (hA : MeasurableSet A) (hABox : A ⊆ B.box C ξ r i) :
    μ (A ∩ B.plaqueUnion C ξ r l τ i) =
      @lintegral P.Ξ P.mΞ (P.quotient.restrict (P.boxIndex ⁻¹' {i})) (fun a => P.kernel a A) := by
  let : MeasurableSpace P.Ξ := P.mΞ
  let J := P.boxIndex ⁻¹' {i}
  have hJ : MeasurableSet J := P.measurable_boxIndex (measurableSet_singleton _)
  rw [← box_inter_plaqueUnions hDisj i, ← inter_assoc, inter_eq_left.mpr hABox, P.disintegration A hA]
  change ∫⁻ a, P.kernel a A ∂P.quotient = ∫⁻ a in J, P.kernel a A ∂P.quotient
  rw [← lintegral_indicator hJ]
  apply lintegral_congr
  intro a
  by_cases ha : a ∈ J
  · rw [indicator_of_mem ha]
  · rw [indicator_of_notMem ha]
    have h : Aᶜ ∈ ae (P.kernel a) := (P.support a).mono fun _ hw h =>
      (Set.disjoint_left.mp (hDisj ha)) hw.2 (hABox h)
    simpa only [compl_compl] using mem_ae_iff.mp h

/-- The disintegration can use the Borel union of its actual index fibres. -/
theorem PlaqueDisintegration.disintegration_carrier
    {C : LyapunovCharts T μ lam δ du ds} {B : BoxFamily M du ds} {ξ r l τ : ℝ}
    (P : PlaqueDisintegration C B ξ r l τ) (A : Set M) (hA : MeasurableSet A) :
    μ (A ∩ P.carrier) = @lintegral P.Ξ P.mΞ P.quotient (fun a => P.kernel a A) := by
  rw [← P.disintegration A hA]
  apply measure_congr
  have hAE : ((⋃ i, B.plaqueUnion C ξ r l τ i) \ P.carrier)ᶜ ∈ ae μ :=
    mem_ae_iff.mpr (by simpa only [compl_compl] using P.carrier_conull)
  filter_upwards [hAE] with x hx
  exact ⟨fun h => ⟨h.1, P.carrier_subset h.2⟩,
    fun h => ⟨h.1, by by_contra hn; exact hx ⟨h.2, hn⟩⟩⟩

theorem PlaqueDisintegration.measure_carrier_eq
    {C : LyapunovCharts T μ lam δ du ds} {B : BoxFamily M du ds} {ξ r l τ : ℝ}
    (P : PlaqueDisintegration C B ξ r l τ) :
    μ P.carrier = μ (⋃ i, B.plaqueUnion C ξ r l τ i) := by
  rw [← univ_inter P.carrier, P.disintegration_carrier univ MeasurableSet.univ,
    ← P.disintegration univ MeasurableSet.univ, univ_inter]

variable [StandardBorelSpace M] [Nonempty M] [IsFiniteMeasure μ]
  {C : LyapunovCharts T μ lam δ du ds} {B : BoxFamily M du ds} {ξ r l τ : ℝ}

/-- Glue the Borel indices of disjoint boxes and disintegrate on their union.
The quotient is restricted to the measurable conull set where the kernel
is supported on its labeled fiber. -/
theorem exists_plaque_disintegration
    (hBoxes : Pairwise (Function.onFun Disjoint (B.box C ξ r)))
    (hIndices : ∀ i : Fin B.N,
      let D := B.plaqueUnion C ξ r l τ i
      ∃ (_hD : MeasurableSet D) (idx : D → M), Measurable idx ∧
        range idx = B.transversal C ξ r l τ i ∧
        ∀ y ∈ B.plaqueCenters C ξ r l τ i,
          ∀ t ∈ B.csTransversal C ξ r i ∩ B.plaqueOf C ξ r τ i y,
            Subtype.val '' (idx ⁻¹' {t}) = B.plaqueOf C ξ r τ i y) :
    Nonempty (PlaqueDisintegration C B ξ r l τ) := by
  classical
  let D := B.plaqueUnion C ξ r l τ
  let S := ⋃ i, D i
  let A := ℕ × M
  choose hD localIndex hLocal _ hFibers using hIndices
  have hS : MeasurableSet S := MeasurableSet.iUnion hD
  have hMem {i : Fin B.N} {x : M} (hx : x ∈ D i) :
      ∃ y ∈ B.plaqueCenters C ξ r l τ i,
        (B.plaqueOf C ξ r τ i y ∩ B.csTransversal C ξ r i).Nonempty ∧ x ∈ B.plaqueOf C ξ r τ i y := by
    obtain ⟨y, hy, h⟩ := mem_iUnion₂.mp hx
    obtain ⟨hc, hL⟩ := mem_iUnion.mp h
    exact ⟨y, hy, hc, hL⟩
  have hBox {i : Fin B.N} {x : M} (hx : x ∈ D i) : x ∈ B.box C ξ r i := by
    obtain ⟨_, _, _, hL⟩ := hMem hx
    exact hL.2
  let f (i : Fin B.N) (x : D i) : A := (i, localIndex i x)
  have hAgree (i j : Fin B.N) (x : M) (hi : x ∈ D i) (hj : x ∈ D j) :
      f i ⟨x, hi⟩ = f j ⟨x, hj⟩ := by
    by_cases h : i = j
    · subst j; rfl
    · exact ((Set.disjoint_left.mp (hBoxes h)) (hBox hi) (hBox hj)).elim
  let F := iUnionLift D f hAgree S Subset.rfl
  have hF : Measurable F := measurable_iUnionLift hAgree Subset.rfl hD
    (fun i => measurable_const.prodMk (hLocal i))
  obtain ⟨idx, hidx, hExt⟩ := (MeasurableEmbedding.subtype_coe hS).exists_measurable_extend hF
    (fun _ => (show Nonempty A from inferInstance))
  have hLabel (i : Fin B.N) (x : D i) : idx x = ((i : ℕ), localIndex i x) := by
    let w : S := ⟨x, mem_iUnion.mpr ⟨i, x.2⟩⟩
    exact (congrFun hExt w).trans (iUnionLift_of_mem w x.2)
  obtain ⟨κ, hκ, hκAE, hIntegral⟩ := Pesin.MeasurablePartition.exists_index_disintegration μ hS hidx
  let ν := (μ.restrict S).map idx
  let fiber (a : A) := {x | x ∈ S ∧ idx x = a}
  let G : Set A := {a | κ a (fiber a)ᶜ = 0}
  have hGraph : MeasurableSet {p : A × M | p.2 ∈ S ∧ idx p.2 = p.1} :=
    (measurable_snd hS).inter (measurableSet_eq_fun (hidx.comp measurable_snd) measurable_fst)
  have hG : MeasurableSet G := measurableSet_eq_fun
    (Kernel.measurable_kernel_prodMk_left hGraph.compl) measurable_const
  have hνG : ∀ᵐ a ∂ν, a ∈ G := hκAE.mono fun _ ha => ae_iff.mp ha
  have hSupport (a : G) : ∀ᵐ x ∂κ a, x ∈ fiber a := ae_iff.mpr a.2
  have hValid (a : G) : ∃ (i : Fin B.N) (y : M), (a.1.1 : ℕ) = (i : ℕ) ∧
      y ∈ B.plaqueCenters C ξ r l τ i ∧ a.1.2 ∈ B.csTransversal C ξ r i ∩ B.plaqueOf C ξ r τ i y := by
    have hMeas : MeasurableSet (fiber a) :=
      hS.inter (measurableSet_eq_fun hidx measurable_const)
    have hOne := (prob_compl_eq_zero_iff hMeas).mp a.2
    have hNonempty : (fiber a).Nonempty := nonempty_iff_ne_empty.mpr fun h => by simp [h] at hOne
    obtain ⟨x, hx, hxIdx⟩ := hNonempty
    obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
    obtain ⟨y, hy, ⟨t, htL, htV⟩, hxL⟩ := hMem hxi
    have hImage : x ∈ Subtype.val '' (localIndex i ⁻¹' {t}) :=
      hFibers i y hy t ⟨htV, htL⟩ ▸ hxL
    obtain ⟨w, hw, rfl⟩ := hImage
    have ha : ((i : ℕ), localIndex i w) = a.1 := (hLabel i w).symm.trans hxIdx
    refine ⟨i, y, (congrArg Prod.fst ha).symm, hy, ?_⟩
    rw [← congrArg Prod.snd ha, show localIndex i w = t from hw]
    exact ⟨htV, htL⟩
  choose i y hi hy ht using hValid
  have hMeasI : Measurable i := by
    have hFin : MeasurableEmbedding (fun j : Fin B.N => j.val) :=
      (measurable_of_countable _).measurableEmbedding Fin.val_injective
    apply hFin.measurable_comp_iff.mp
    rw [show Fin.val ∘ i = fun a : G => a.1.1 from funext fun a => (hi a).symm]
    exact measurable_fst.comp (measurable_subtype_coe : Measurable (Subtype.val : G → A))
  have hFiberEq (a : G) : fiber a = B.plaqueOf C ξ r τ (i a) (y a) := by
    have hL := hFibers (i a) (y a) (hy a) a.1.2 (ht a)
    ext w
    constructor
    · rintro ⟨hw, ha⟩
      obtain ⟨j, hj⟩ := mem_iUnion.mp hw
      have hEq : ((j : ℕ), localIndex j ⟨w, hj⟩) = a.1 := (hLabel j ⟨w, hj⟩).symm.trans ha
      have hj' : j = i a := Fin.ext ((congrArg Prod.fst hEq).trans (hi a))
      subst j
      rw [← hL]
      exact ⟨⟨w, hj⟩, congrArg Prod.snd hEq, rfl⟩
    · intro hw
      rw [← hL] at hw
      obtain ⟨v, hv, rfl⟩ := hw
      exact ⟨mem_iUnion.mpr ⟨i a, v.2⟩,
        (hLabel (i a) v).trans (Prod.ext (hi a).symm hv)⟩
  let ν' := ν.comap (Subtype.val : G → A)
  let κ' := κ.comap (Subtype.val : G → A) measurable_subtype_coe
  refine ⟨{
    Ξ := G
    mΞ := inferInstance
    standardBorelSpace_Ξ := hG.standardBorel
    boxIndex := i
    measurable_boxIndex := hMeasI
    label := fun a => a.1.2
    measurable_label := measurable_snd.comp measurable_subtype_coe
    ctr := y
    quotient := ν'
    isFiniteMeasure_quotient := inferInstance
    kernel := κ'
    isMarkovKernel_kernel := inferInstanceAs (IsMarkovKernel κ')
    centers := fun a => ⟨hy a, ht a⟩
    disjoint := ?_
    support := ?_
    exists_ambientIndex := ?_
    measurableSet_union := hS
    carrier := S ∩ idx ⁻¹' G
    measurableSet_carrier := hS.inter (hidx hG)
    carrier_eq := ?_
    carrier_subset := inter_subset_left
    carrier_conull := ?_
    disintegration := ?_ }⟩
  · intro a b hab
    change Disjoint (B.plaqueOf C ξ r τ (i a) (y a)) (B.plaqueOf C ξ r τ (i b) (y b))
    rw [← hFiberEq a, ← hFiberEq b]
    exact Set.disjoint_left.mpr fun _ ha hb => hab (Subtype.ext (ha.2.symm.trans hb.2))
  · intro a
    rw [← hFiberEq a]
    exact hSupport a
  · intro hNonempty
    let : Nonempty G := hNonempty
    let e := MeasurableEmbedding.subtype_coe hG
    refine ⟨e.invFun ∘ idx, e.measurable_invFun.comp hidx, ?_⟩
    intro a w hw
    have h : w ∈ fiber a := by rwa [hFiberEq a]
    change e.invFun (idx w) = a
    rw [h.2]
    exact e.leftInverse_invFun a
  · ext w
    constructor
    · rintro ⟨hwS, hwG⟩
      let a : G := ⟨idx w, hwG⟩
      refine mem_iUnion.mpr ⟨a, ?_⟩
      rw [← hFiberEq a]
      exact ⟨hwS, rfl⟩
    · intro hw
      obtain ⟨a, ha⟩ := mem_iUnion.mp hw
      rw [← hFiberEq a] at ha
      refine ⟨ha.1, ?_⟩
      change idx w ∈ G
      rw [ha.2]
      exact a.2
  · have hZero : ν Gᶜ = 0 := mem_ae_iff.mp hνG
    have hEq : S \ (S ∩ idx ⁻¹' G) = ((idx ⁻¹' Gᶜ) ∩ S) := by
      ext w
      simp only [Set.mem_sdiff, mem_inter_iff, mem_preimage, mem_compl_iff]
      tauto
    rw [hEq, ← Measure.restrict_apply (hidx hG.compl), ← Measure.map_apply hidx hG.compl]
    exact hZero
  · intro P hP
    change μ (P ∩ S) = ∫⁻ a : G, κ (a : A) P ∂(ν.comap Subtype.val)
    rw [lintegral_subtype_comap hG (fun a : A => κ a P), Measure.restrict_eq_self_of_ae_mem hνG]
    exact hIntegral P hP

end RenormalisationCLT.Pesin.Maldonado.BoxFamily
