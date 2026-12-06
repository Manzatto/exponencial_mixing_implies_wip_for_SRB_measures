import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Instances.Real.Lemmas

/-! Continuity of exact holonomy defined by a closed backward-orbit relation. -/

open Set Topology

noncomputable section

namespace RenormalisationCLT.Pesin

variable {X Y M : Type*} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace Y]
  [PseudoMetricSpace M]

/-- If an exact partner is unique in the compact target transversal, the
closed backward-orbit criterion makes the parameter map continuous. -/
theorem exists_continuous_partner_of_closed_backward_approach
    (T : M ≃ₜ M) {f : X → M} {g : X × Y → M} (hf : Continuous f) (hg : Continuous g)
    (d : ℕ → ℝ)
    (hUnique : ∀ x : X, ∃! y : Y, ∀ n : ℕ,
      dist ((⇑T.symm)^[n] (g (x, y))) ((⇑T.symm)^[n] (f x)) ≤ d n) :
    ∃ h : X → Y, Continuous h ∧ ∀ x n,
      dist ((⇑T.symm)^[n] (g (x, h x))) ((⇑T.symm)^[n] (f x)) ≤ d n := by
  have hChoose (x : X) : ∃ y : Y, (∀ n : ℕ,
      dist ((⇑T.symm)^[n] (g (x, y))) ((⇑T.symm)^[n] (f x)) ≤ d n) ∧
      ∀ y' : Y, (∀ n : ℕ, dist ((⇑T.symm)^[n] (g (x, y'))) ((⇑T.symm)^[n] (f x)) ≤ d n) → y' = y :=
    hUnique x
  choose h hRel hUniq using hChoose
  refine ⟨h, ?_, hRel⟩
  let R : Set (X × Y) := {p | ∀ n : ℕ,
    dist ((⇑T.symm)^[n] (g p)) ((⇑T.symm)^[n] (f p.1)) ≤ d n}
  have hClosed : IsClosed R := by
    have hEq : R = ⋂ n : ℕ, {p | dist ((⇑T.symm)^[n] (g p)) ((⇑T.symm)^[n] (f p.1)) ≤ d n} := by
      ext p
      simp [R]
    rw [hEq]
    refine isClosed_iInter fun n => isClosed_le ?_ continuous_const
    exact ((T.symm.continuous.iterate n).comp hg).dist
      (((T.symm.continuous.iterate n).comp hf).comp continuous_fst)
  apply continuous_iff_isClosed.2
  intro S hS
  have hEq : h ⁻¹' S = Prod.fst '' (R ∩ (univ ×ˢ S)) := by
    ext x
    constructor
    · intro hx
      exact ⟨(x, h x), ⟨hRel x, mem_univ _, hx⟩, rfl⟩
    · rintro ⟨⟨_, y⟩, ⟨hy, _, hyS⟩, rfl⟩
      rwa [hUniq _ y hy] at hyS
  rw [hEq]
  exact isClosedMap_fst_of_compactSpace _ (hClosed.inter (isClosed_univ.prod hS))

/-- A continuous family of plaque parameters descends to a continuous
family over the compact set of reference slice labels. -/
theorem exists_continuous_descend_product_of_compact
    {A B U V : Type*} [TopologicalSpace A] [CompactSpace A] [TopologicalSpace B] [T2Space B]
    [TopologicalSpace U] [CompactSpace U] [T2Space U] [TopologicalSpace V]
    {p : A → B} (hp : Continuous p) (hSurj : Function.Surjective p)
    {f : A × U → V} (hf : Continuous f)
    (hFibers : ∀ {x y : A}, p x = p y → ∀ u, f (x, u) = f (y, u)) :
    ∃ g : B × U → V, Continuous g ∧ ∀ x u, g (p x, u) = f (x, u) := by
  choose q hq using hSurj
  let g (t : B × U) := f (q t.1, t.2)
  let Q (t : A × U) := (p t.1, t.2)
  have hQ : Continuous Q := (hp.comp continuous_fst).prodMk continuous_snd
  have hQS : Function.Surjective Q := fun ⟨b, u⟩ => ⟨(q b, u), Prod.ext (hq b) rfl⟩
  have hEq (x : A) (u : U) : g (p x, u) = f (x, u) := hFibers (hq (p x)) u
  refine ⟨g, ?_, hEq⟩
  apply (Topology.IsQuotientMap.of_surjective_continuous hQS hQ).continuous_iff.mpr
  convert hf using 1
  ext ⟨x, u⟩
  exact hEq _ _

end RenormalisationCLT.Pesin
