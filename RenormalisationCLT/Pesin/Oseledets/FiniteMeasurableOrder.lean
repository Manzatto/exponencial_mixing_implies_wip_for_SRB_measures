import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Data.Finset.Sort

/-! Measurable increasing enumeration of the distinct values of a finite family. -/

open MeasureTheory Set

noncomputable section

namespace RenormalisationCLT.Pesin

variable {X : Type*} [MeasurableSpace X] [Nonempty X] {d : ℕ}

/-- A finite collection of measurable real functions admits a measurable
increasing enumeration of its distinct values. The padded enumeration
depends only on the finite tuple of values. -/
theorem exists_measurable_ordered_image (f : X → Fin d → ℝ)
    (hf : ∀ j, Measurable fun x => f x j) :
    ∃ (k : X → ℕ) (χ : X → ℕ → ℝ),
      Measurable k ∧ (∀ i, Measurable fun x => χ x i) ∧
      (∀ x y, f x = f y → k x = k y ∧ ∀ i, χ x i = χ y i) ∧
      ∀ x, k x ≤ d ∧ StrictMonoOn (χ x) (Iio (k x)) ∧
        (∀ j : Fin d, ∃ i < k x, χ x i = f x j) ∧
        (∀ i < k x, ∃ j : Fin d, χ x i = f x j) := by
  classical
  let P := Fin d → Fin d → Bool
  let relation (x : X) : P := fun i j => decide (f x i ≤ f x j)
  have hRel : Measurable relation := by
    apply measurable_pi_iff.mpr
    intro i
    apply measurable_pi_iff.mpr
    intro j
    change Measurable (fun x => decide (f x i ≤ f x j))
    intro U _
    have hle := measurableSet_le (hf i) (hf j)
    by_cases ht : true ∈ U <;> by_cases hfalse : false ∈ U
    · convert (MeasurableSet.univ : MeasurableSet (univ : Set X)) using 1
      ext x
      by_cases h : f x i ≤ f x j <;> simp [h, ht, hfalse]
    · convert hle using 1
      ext x
      by_cases h : f x i ≤ f x j <;> simp [h, ht, hfalse]
    · convert hle.compl using 1
      ext x
      by_cases h : f x i ≤ f x j <;> simp [h, ht, hfalse]
    · convert (MeasurableSet.empty : MeasurableSet (∅ : Set X)) using 1
      ext x
      by_cases h : f x i ≤ f x j <;> simp [h, ht, hfalse]
  let rep (p : P) : X := if h : p ∈ range relation then h.choose else Classical.choice ‹Nonempty X›
  have hRep (p : P) (hp : p ∈ range relation) : relation (rep p) = p := by
    have hr : rep p = hp.choose := dite_eq_left hp
    rw [hr]
    exact hp.choose_spec
  let S (p : P) := Finset.univ.image (f (rep p))
  let k (x : X) := (S (relation x)).card
  have hIndex (p : P) (i : Fin (S p).card) :
      ∃ j : Fin d, f (rep p) j = (S p).orderEmbOfFin rfl i := by
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp ((S p).orderEmbOfFin_mem rfl i)
    exact ⟨j, hj⟩
  let jOf (p : P) (i : Fin (S p).card) : Fin d := (hIndex p i).choose
  have hjOf (p : P) (i : Fin (S p).card) :
      f (rep p) (jOf p i) = (S p).orderEmbOfFin rfl i := (hIndex p i).choose_spec
  let atRelation (p : P) (i : ℕ) (x : X) :=
    if h : i < (S p).card then f x (jOf p ⟨i, h⟩) else 0
  let χ (x : X) (i : ℕ) := atRelation (relation x) i x
  have hComp (x : X) (i j : Fin d) :
      f (rep (relation x)) i ≤ f (rep (relation x)) j ↔ f x i ≤ f x j := by
    have h := congrFun (congrFun (hRep (relation x) ⟨x, rfl⟩) i) j
    change decide (f (rep (relation x)) i ≤ f (rep (relation x)) j) = decide (f x i ≤ f x j) at h
    constructor
    · intro hl
      have := h.symm.trans (decide_eq_true hl)
      exact of_decide_eq_true this
    · intro hr
      have := h.trans (decide_eq_true hr)
      exact of_decide_eq_true this
  have hχ (x : X) (i : ℕ) (hi : i < k x) : χ x i = f x (jOf (relation x) ⟨i, hi⟩) := by
    exact dite_eq_left hi
  refine ⟨k, χ, (measurable_of_finite fun p : P => (S p).card).comp hRel, ?_, ?_, ?_⟩
  · intro i U hU
    have hMeas (p : P) : Measurable (atRelation p i) := by
      by_cases hi : i < (S p).card
      · simpa only [atRelation, dite_eq_left hi] using hf (jOf p ⟨i, hi⟩)
      · simpa only [atRelation, dite_eq_right hi] using (measurable_const : Measurable fun _ : X => (0 : ℝ))
    have hSet : (fun x => χ x i) ⁻¹' U =
        ⋃ p : P, (relation ⁻¹' {p}) ∩ (atRelation p i ⁻¹' U) := by
      ext x
      constructor
      · intro hx
        exact mem_iUnion.mpr ⟨relation x, rfl, hx⟩
      · intro hx
        obtain ⟨p, hp, hx⟩ := mem_iUnion.mp hx
        have hp' : relation x = p := hp
        exact mem_preimage.mpr (by simpa only [χ, hp'] using (mem_preimage.mp hx))
    rw [hSet]
    exact MeasurableSet.iUnion fun p => (hRel (measurableSet_singleton p)).inter (hMeas p hU)
  · intro x y hxy
    have hRelEq : relation x = relation y := by funext i j; simp only [relation, hxy]
    have hAtRelation (p : P) (i : ℕ) : atRelation p i x = atRelation p i y := by
      by_cases hi : i < (S p).card
      · simp only [atRelation, dite_eq_left hi, hxy]
      · simp only [atRelation, dite_eq_right hi]
    exact ⟨congrArg (fun p => (S p).card) hRelEq,
      fun i => (hAtRelation (relation x) i).trans (by
        change atRelation (relation x) i y = atRelation (relation y) i y
        rw [hRelEq])⟩
  · intro x
    refine ⟨(Finset.card_image_le (s := (Finset.univ : Finset (Fin d)))).trans_eq (by simp),
      ?_, ?_, ?_⟩
    · intro i hi h hh hlt
      have hi' : i < k x := hi
      have hh' : h < k x := hh
      let a := jOf (relation x) ⟨i, hi'⟩
      let b := jOf (relation x) ⟨h, hh'⟩
      have hlt' : f (rep (relation x)) a < f (rep (relation x)) b := by
        dsimp [a, b]
        rw [hjOf, hjOf]
        exact (S (relation x)).orderEmbOfFin rfl |>.strictMono hlt
      rw [hχ x i hi', hχ x h hh']
      exact lt_iff_le_not_ge.mpr ⟨(hComp x a b).mp hlt'.le,
        fun hle => hlt'.not_ge ((hComp x b a).mpr hle)⟩
    · intro j
      have hMem : f (rep (relation x)) j ∈ S (relation x) := Finset.mem_image_of_mem _ (Finset.mem_univ _)
      obtain ⟨i, hi⟩ := (Finset.range_orderEmbOfFin (S (relation x)) rfl).ge hMem
      refine ⟨i, i.isLt, ?_⟩
      rw [hχ x i i.isLt]
      have he := (hjOf (relation x) i).trans hi
      exact le_antisymm ((hComp x _ _).mp he.le) ((hComp x _ _).mp he.ge)
    · intro i hi
      exact ⟨jOf (relation x) ⟨i, hi⟩, hχ x i hi⟩

end RenormalisationCLT.Pesin
