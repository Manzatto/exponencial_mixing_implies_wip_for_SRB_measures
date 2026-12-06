import RenormalisationCLT.Pesin.Defs.SRB
import Mathlib.Topology.Maps.Proper.Basic

open MeasureTheory Set Topology

noncomputable section

namespace RenormalisationCLT.Pesin.MeasurablePartition

section Graph

/-- A fixed sequence of backward distance bounds defines a closed
incidence relation. All times are included and no asymptotic cutoff is needed. -/
theorem isClosed_backwardOrbitBand {X : Type*} [MetricSpace X] (T : X ≃ₜ X) (w : ℕ → ℝ) :
    IsClosed {p : X × X | ∀ n : ℕ, dist (T.symm^[n] p.1) (T.symm^[n] p.2) ≤ w n} := by
  have hEq : {p : X × X | ∀ n : ℕ, dist (T.symm^[n] p.1) (T.symm^[n] p.2) ≤ w n} =
      ⋂ n : ℕ, {p : X × X | dist (T.symm^[n] p.1) (T.symm^[n] p.2) ≤ w n} := by
    ext p
    simp only [mem_ofPred_eq, mem_iInter]
  rw [hEq]
  exact isClosed_iInter fun n =>
    isClosed_le (((T.symm.continuous.iterate n).comp continuous_fst).dist
      ((T.symm.continuous.iterate n).comp continuous_snd)) continuous_const

/-- Incidence through a common center is a closed relation when the
underlying incidence is closed and the set of centers is compact. -/
theorem isClosed_incidence_of_compact_centers {C X : Type*} [TopologicalSpace C] [TopologicalSpace X]
    {K : Set C} (hK : IsCompact K) {R : Set (C × X)} (hR : IsClosed R) :
    IsClosed {p : X × X | ∃ z ∈ K, (z, p.1) ∈ R ∧ (z, p.2) ∈ R} := by
  let := isCompact_iff_compactSpace.mp hK
  let S : Set (K × (X × X)) := {q | ((q.1 : C), q.2.1) ∈ R ∧ ((q.1 : C), q.2.2) ∈ R}
  have h₁ : Continuous (fun q : K × (X × X) => ((q.1 : C), q.2.1)) :=
    (continuous_subtype_val.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd)
  have h₂ : Continuous (fun q : K × (X × X) => ((q.1 : C), q.2.2)) :=
    (continuous_subtype_val.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd)
  have hS : IsClosed S := (hR.preimage h₁).inter (hR.preimage h₂)
  have hEq : Prod.snd '' S = {p : X × X | ∃ z ∈ K, (z, p.1) ∈ R ∧ (z, p.2) ∈ R} := by
    ext p
    constructor
    · rintro ⟨⟨z, p⟩, hp, rfl⟩
      exact ⟨z, z.property, hp⟩
    · rintro ⟨z, hz, hp⟩
      exact ⟨(⟨z, hz⟩, p), hp, rfl⟩
  rw [← hEq]
  exact isClosedMap_snd_of_compactSpace _ hS

/-- A Borel relation with at most one value at each point is a measurable
function on its Borel domain. This turns a relation of plaque incidence
with a unique transversal intersection into a measurable index. -/
theorem exists_measurable_of_singleValued_graph {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [StandardBorelSpace X] [StandardBorelSpace Y]
    {G : Set (X × Y)} (hG : MeasurableSet G) (hUnique : InjOn Prod.fst G) :
    ∃ (D : Set X) (f : D → Y), MeasurableSet D ∧ Measurable f ∧
      G = (fun x : D => ((x : X), f x)) '' univ := by
  let := hG.standardBorel
  let proj : G → X := fun p => p.1.1
  have hproj : Measurable proj := measurable_fst.comp measurable_subtype_coe
  have hInj : Function.Injective proj := fun p q hpq =>
    Subtype.ext (hUnique p.property q.property hpq)
  let e := (hproj.measurableEmbedding hInj).equivRange
  let f : range proj → Y := fun x => (e.symm x).1.2
  have hf : Measurable f := (measurable_snd.comp measurable_subtype_coe).comp e.symm.measurable
  have hcoe (q : G) : ((e q : range proj) : X) = q.1.1 := by simp [e, proj]
  have hLeft (x : range proj) : (e.symm x).1.1 = (x : X) := by
    rw [← hcoe, e.apply_symm_apply]
  refine ⟨range proj, f, (hproj.measurableEmbedding hInj).measurableSet_range, hf, ?_⟩
  ext p
  constructor
  · intro hp
    let q : G := ⟨p, hp⟩
    refine ⟨e q, mem_univ _, ?_⟩
    exact Prod.ext (hcoe q) (congrArg (fun q : G => q.1.2) (e.symm_apply_apply q))
  · rintro ⟨x, _, rfl⟩
    have hv : (e.symm x).1 = ((x : X), f x) := Prod.ext (hLeft x) rfl
    change ((x : X), f x) ∈ G
    rw [← hv]
    exact (e.symm x).property

/-- A Borel box inherits a measurable index from a transversal meeting each
plaque once, provided the plaques are presented by a closed incidence
relation with a compact set of centers. -/
theorem exists_plaqueIndex_of_closed_incidence {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [SecondCountableTopology X] [BorelSpace X] [StandardBorelSpace X] {K Q V : Set X}
    (hK : IsCompact K)
    (hQ : MeasurableSet Q) (hV : MeasurableSet V) {R : Set (X × X)} (hR : IsClosed R)
    (hCross : ∀ z ∈ K, ∃ t ∈ V, (z, t) ∈ R)
    (hUnique : ∀ y ∈ Q, ∀ t ∈ V, ∀ t' ∈ V,
      (∃ z ∈ K, (z, y) ∈ R ∧ (z, t) ∈ R) →
      (∃ z ∈ K, (z, y) ∈ R ∧ (z, t') ∈ R) → t = t') :
    ∃ (D : Set X) (idx : D → X), MeasurableSet D ∧ Measurable idx ∧
      D = {y ∈ Q | ∃ z ∈ K, (z, y) ∈ R} ∧
      ∀ y : D, idx y ∈ V ∧ ∃ z ∈ K, (z, y.1) ∈ R ∧ (z, idx y) ∈ R := by
  let G : Set (X × X) :=
    (Q ×ˢ V) ∩ {p | ∃ z ∈ K, (z, p.1) ∈ R ∧ (z, p.2) ∈ R}
  have hG : MeasurableSet G := (hQ.prod hV).inter
    (isClosed_incidence_of_compact_centers hK hR).measurableSet
  have hInj : InjOn Prod.fst G := by
    intro a ha b hb hab
    apply Prod.ext hab
    have hB : ∃ z ∈ K, (z, a.1) ∈ R ∧ (z, b.2) ∈ R := by
      rw [hab]
      exact hb.2
    exact hUnique a.1 ha.1.1 a.2 ha.1.2 b.2 hb.1.2 ha.2 hB
  obtain ⟨D, idx, hD, hidx, hEq⟩ := exists_measurable_of_singleValued_graph hG hInj
  have hGidx (y : D) : (y.1, idx y) ∈ G := by
    rw [hEq]
    exact mem_image_of_mem _ (mem_univ y)
  refine ⟨D, idx, hD, hidx, ?_, fun y => ⟨(hGidx y).1.2, (hGidx y).2⟩⟩
  ext y
  constructor
  · intro hy
    exact ⟨(hGidx ⟨y, hy⟩).1.1, let ⟨z, hz, hzy, _⟩ := (hGidx ⟨y, hy⟩).2; ⟨z, hz, hzy⟩⟩
  · rintro ⟨hy, z, hz, hzy⟩
    obtain ⟨t, ht, hzt⟩ := hCross z hz
    have hPair : (y, t) ∈ G := ⟨⟨hy, ht⟩, z, hz, hzy, hzt⟩
    rw [hEq] at hPair
    obtain ⟨q, _, hq⟩ := hPair
    have he : (q : X) = y := congrArg Prod.fst hq
    rw [← he]
    exact q.property

/-- Given a closed presentation of plaques with compact centers, the
transversal labels form a Borel set and their fibers are the whole plaques. -/
theorem exists_plaqueIndex_eqOn_fibers {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [SecondCountableTopology X] [BorelSpace X] [StandardBorelSpace X] {K Q V : Set X}
    (hK : IsCompact K) (hQ : MeasurableSet Q) (hV : MeasurableSet V)
    {R : Set (X × X)} (hR : IsClosed R) {L : X → Set X}
    (hL : ∀ z ∈ K, L z = {y ∈ Q | (z, y) ∈ R}) (hVQ : V ⊆ Q)
    (hCross : ∀ z ∈ K, ∃! t, t ∈ V ∩ L z)
    (hDisj : ∀ z ∈ K, ∀ z' ∈ K, L z = L z' ∨ Disjoint (L z) (L z')) :
    let D := ⋃ z ∈ K, L z
    ∃ (_hD : MeasurableSet D) (idx : D → X), Measurable idx ∧
      range idx = V ∩ D ∧
      ∀ z ∈ K, ∀ t ∈ V ∩ L z, (↑) '' (idx ⁻¹' {t}) = L z := by
  let D := ⋃ z ∈ K, L z
  have hCrossR (z : X) (hz : z ∈ K) : ∃ t ∈ V, (z, t) ∈ R := by
    obtain ⟨t, ht, _⟩ := hCross z hz
    exact ⟨t, ht.1, (hL z hz ▸ ht.2).2⟩
  have heq {z z' y : X} (hz : z ∈ K) (hz' : z' ∈ K) (hy : y ∈ L z) (hy' : y ∈ L z') :
      L z = L z' := (hDisj z hz z' hz').resolve_right fun h =>
    (Set.disjoint_left.mp h) hy hy'
  have hUnique (y : X) (hy : y ∈ Q) (t : X) (ht : t ∈ V) (t' : X) (ht' : t' ∈ V)
      (h₁ : ∃ z ∈ K, (z, y) ∈ R ∧ (z, t) ∈ R)
      (h₂ : ∃ z ∈ K, (z, y) ∈ R ∧ (z, t') ∈ R) : t = t' := by
    obtain ⟨z, hz, hzy, hzt⟩ := h₁
    obtain ⟨z', hz', hzy', hzt'⟩ := h₂
    have hy₁ : y ∈ L z := (hL z hz).symm ▸ ⟨hy, hzy⟩
    have hy₂ : y ∈ L z' := (hL z' hz').symm ▸ ⟨hy, hzy'⟩
    have ht₁ : t ∈ L z := (hL z hz).symm ▸ ⟨hVQ ht, hzt⟩
    have ht₂ : t' ∈ L z' := (hL z' hz').symm ▸ ⟨hVQ ht', hzt'⟩
    rw [← heq hz hz' hy₁ hy₂] at ht₂
    obtain ⟨a, _, ha⟩ := hCross z hz
    exact (ha t ⟨ht, ht₁⟩).trans (ha t' ⟨ht', ht₂⟩).symm
  obtain ⟨D', idx, hD', hi, hDomain, hIndex⟩ :=
    exists_plaqueIndex_of_closed_incidence hK hQ hV hR hCrossR hUnique
  have hEq : D' = D := by
    rw [hDomain]
    ext y
    simp only [D, mem_iUnion, mem_ofPred_eq]
    constructor
    · rintro ⟨hy, z, hz, hr⟩
      exact ⟨z, hz, (hL z hz).symm ▸ ⟨hy, hr⟩⟩
    · rintro ⟨z, hz, hy⟩
      rw [hL z hz] at hy
      exact ⟨hy.1, z, hz, hy.2⟩
  subst hEq
  have hDQ : D ⊆ Q := by
    rw [hDomain]
    exact fun _ h => h.1
  have hIdx (y : D) : idx y ∈ V ∧ ∃ z ∈ K, y.1 ∈ L z ∧ idx y ∈ L z := by
    obtain ⟨ht, z, hz, hzy, hzt⟩ := hIndex y
    have hyQ : y.1 ∈ Q := hDQ y.property
    refine ⟨ht, z, hz, ?_, ?_⟩
    · rw [hL z hz]
      exact ⟨hyQ, hzy⟩
    · rw [hL z hz]
      exact ⟨hVQ ht, hzt⟩
  have hMem (z : X) (hz : z ∈ K) (y : X) (hy : y ∈ L z) : y ∈ D :=
    mem_iUnion₂.mpr ⟨z, hz, hy⟩
  have hFiber (z : X) (hz : z ∈ K) (t : X) (ht : t ∈ V ∩ L z) (y : D)
      (hy : y.1 ∈ L z) : idx y = t := by
    obtain ⟨ht', z', hz', hzy', hzt'⟩ := hIdx y
    rw [← heq hz hz' hy hzy'] at hzt'
    obtain ⟨a, _, ha⟩ := hCross z hz
    exact (ha _ ⟨ht', hzt'⟩).trans (ha _ ht).symm
  refine ⟨hD', idx, hi, ?_, ?_⟩
  · ext t
    constructor
    · rintro ⟨y, rfl⟩
      obtain ⟨ht, z, hz, _, hzt⟩ := hIdx y
      exact ⟨ht, hMem z hz _ hzt⟩
    · rintro ⟨ht, htd⟩
      obtain ⟨z, hz, hzt⟩ := mem_iUnion₂.mp htd
      exact ⟨⟨t, htd⟩, hFiber z hz t ⟨ht, hzt⟩ _ hzt⟩
  · intro z hz t ht
    ext y
    constructor
    · rintro ⟨y, hy, rfl⟩
      change idx y = t at hy
      obtain ⟨_, z', hz', hzy', hzt'⟩ := hIdx y
      rw [hy] at hzt'
      rwa [heq hz hz' ht.2 hzt']
    · intro hy
      exact ⟨⟨y, hMem z hz y hy⟩, hFiber z hz t ht _ hy, rfl⟩

end Graph

section PlaqueCoordinates

variable {X A U : Type*} [MeasurableSpace X] [MeasurableSpace A] [MeasurableSpace U]
  [StandardBorelSpace X] [StandardBorelSpace A] [StandardBorelSpace U]

/-- If a plaque label and its horizontal coordinate determine the ambient point,
the inverse coordinates are jointly measurable on their Borel image. -/
theorem exists_plaqueParam_of_index_and_read {D : Set X} (hD : MeasurableSet D)
    {idx : D → A} {read : D → U} (hidx : Measurable idx) (hread : Measurable read)
    (hInj : Function.Injective fun y : D => (idx y, read y)) :
    ∃ (S : Set (A × U)) (φ : S → X), MeasurableSet S ∧ MeasurableEmbedding φ ∧
      range φ = D ∧
      (∀ y : D, (idx y, read y) ∈ S) ∧
      ∀ p : S, ∃ y : D, (y : X) = φ p ∧ (idx y, read y) = p.1 := by
  let := hD.standardBorel
  let e := (hidx.prodMk hread |>.measurableEmbedding hInj).equivRange
  let φ := fun p => (e.symm p : D).1
  have hS : MeasurableSet (range fun y : D => (idx y, read y)) :=
    (hidx.prodMk hread |>.measurableEmbedding hInj).measurableSet_range
  refine ⟨_, φ, hS, (MeasurableEmbedding.subtype_coe hD).comp e.symm.measurableEmbedding,
    ?_, fun y => mem_range_self y, ?_⟩
  · ext y
    constructor
    · rintro ⟨p, rfl⟩
      exact (e.symm p).2
    · intro hy
      exact ⟨e ⟨y, hy⟩, congrArg Subtype.val (e.symm_apply_apply ⟨y, hy⟩)⟩
  · intro p
    refine ⟨e.symm p, rfl, ?_⟩
    have he (y : D) : (↑(e y) : A × U) = (idx y, read y) := by simp [e]
    exact (he _).symm.trans (congrArg Subtype.val (e.apply_symm_apply p))

end PlaqueCoordinates

variable {M A U : Type*} [MeasurableSpace M] [MeasurableSpace A] [MeasurableSpace U]
  [StandardBorelSpace A]

/-- The restriction of a measurable product parametrization to a Borel
domain has a measurable partition into its plaque fibers. A separate first
bit places the complement of the parametrized set in a different atom. -/
theorem exists_of_productEmbedding {S : Set (A × U)} {φ : S → M}
    (hφ : MeasurableEmbedding φ) :
    ∃ (P : MeasurablePartition M) (key : A → ℕ → Bool), MeasurableEmbedding key ∧
      (∀ p : S, P.index (φ p) = key p.1.1) ∧
      ∀ p : S, P.atom (φ p) = φ '' {q | q.1.1 = p.1.1} := by
  classical
  let π : S → A := fun p => p.1.1
  have hπ : Measurable π := measurable_fst.comp measurable_subtype_coe
  let P : MeasurablePartition M :=
    { gen := fun
        | 0 => range φ
        | n + 1 => φ '' (π ⁻¹' MeasurableSpace.natGeneratingSequence A n)
      measurableSet_gen := fun
        | 0 => hφ.measurableSet_range
        | n + 1 => hφ.measurableSet_image.mpr (hπ (MeasurableSpace.measurableSet_natGeneratingSequence n)) }
  let key : A → ℕ → Bool := fun a n =>
    Nat.casesOn n true (MeasurableSpace.mapNatBool A a)
  have hkeyM : Measurable key := Measurable.of_eval fun
    | 0 => measurable_const
    | n + 1 => (measurable_pi_apply n).comp (MeasurableSpace.measurable_mapNatBool A)
  have hkeyI : Function.Injective key := by
    intro a b hab
    apply MeasurableSpace.injective_mapNatBool A
    exact funext fun n => congrFun hab (n + 1)
  have hindex (p : S) : P.index (φ p) = key (π p) := by
    funext n
    cases n with
    | zero => simp [P, key, index]
    | succ n =>
      change decide (φ p ∈ φ '' (π ⁻¹' MeasurableSpace.natGeneratingSequence A n)) =
        decide (π p ∈ MeasurableSpace.natGeneratingSequence A n)
      rw [hφ.injective.mem_set_image, mem_preimage]
  refine ⟨P, key, hkeyM.measurableEmbedding hkeyI, hindex, ?_⟩
  intro p
  ext y
  constructor
  · intro hy
    have hY : P.index y = P.index (φ p) := hy
    have hY₀ : P.index y 0 = true := by
      rw [hY, hindex]
      rfl
    have hrange : y ∈ range φ := by
      change decide (y ∈ range φ) = true at hY₀
      exact of_decide_eq_true hY₀
    obtain ⟨q, rfl⟩ := hrange
    rw [hindex, hindex] at hY
    exact ⟨q, hkeyI hY, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    change P.index (φ q) = P.index (φ p)
    rw [hindex, hindex, show π q = π p from hq]

end RenormalisationCLT.Pesin.MeasurablePartition
