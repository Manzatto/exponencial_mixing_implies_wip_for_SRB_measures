import RenormalisationCLT.Pesin.Maldonado.Proofs.Lemma52EffectiveBounds
import RenormalisationCLT.Pesin.Maldonado.Proofs.Lemma52Refinement

/-! Refining a reference transversal and taking the saturation of its cells.
The construction receives the measurable transverse projection and its
within-leaf orbit bound (F3). -/

open Set Metric MeasureTheory
open scoped ENNReal NNReal

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado

/-- A Borel graph with one point in every fibre over `S` defines a measurable
projection there. The value outside `S` is an arbitrary fixed point. -/
theorem exists_measurable_projection_of_unique_graph {X : Type*}
    [MeasurableSpace X] [StandardBorelSpace X] (x₀ : X)
    {S : Set X} (hS : MeasurableSet S) {G : Set (X × X)} (hG : MeasurableSet G)
    (hGS : G ⊆ S ×ˢ univ) (hUnique : ∀ x ∈ S, ∃! y, (x, y) ∈ G) :
    ∃ π : X → X, Measurable π ∧ (∀ x ∈ S, (x, π x) ∈ G) ∧
      (∀ x ∉ S, π x = x₀) := by
  classical
  let π (x : X) := if hx : x ∈ S then (hUnique x hx).exists.choose else x₀
  have hπG (x : X) (hx : x ∈ S) : (x, π x) ∈ G := by
    rw [show π x = (hUnique x hx).exists.choose by simp [π, hx]]
    exact (hUnique x hx).exists.choose_spec
  have hπOut (x : X) (hx : x ∉ S) : π x = x₀ := by simp [π, hx]
  refine ⟨π, ?_, hπG, hπOut⟩
  intro A hA
  have hFst : InjOn Prod.fst G := by
    rintro ⟨x, y⟩ hxy ⟨x', y'⟩ hxy' heq
    change x = x' at heq
    subst x'
    have hx := (hGS hxy).1
    have hy : y = y' := (hUnique x hx).unique hxy hxy'
    rw [hy]
  have hIn : S ∩ π ⁻¹' A = Prod.fst '' (G ∩ (univ ×ˢ A)) := by
    ext x
    constructor
    · rintro ⟨hx, hxA⟩
      exact ⟨(x, π x), ⟨hπG x hx, mem_univ _, hxA⟩, rfl⟩
    · rintro ⟨⟨y, z⟩, ⟨hyz, _, hz⟩, rfl⟩
      have hy := (hGS hyz).1
      have heq : π y = z := (hUnique y hy).unique (hπG y hy) hyz
      exact ⟨hy, show π y ∈ A by rwa [heq]⟩
  have hInMeas : MeasurableSet (S ∩ π ⁻¹' A) := by
    rw [hIn]
    exact (hG.inter (MeasurableSet.univ.prod hA)).image_of_measurable_injOn measurable_fst
      (hFst.mono inter_subset_left)
  have hOut : Sᶜ ∩ π ⁻¹' A = Sᶜ ∩ {x : X | x₀ ∈ A} := by
    ext x
    constructor
    · rintro ⟨hx, hxA⟩
      change π x ∈ A at hxA
      exact ⟨hx, show x₀ ∈ A by rwa [hπOut x hx] at hxA⟩
    · rintro ⟨hx, hxA⟩
      exact ⟨hx, show π x ∈ A by rw [hπOut x hx]; exact hxA⟩
  have hOutMeas : MeasurableSet (Sᶜ ∩ π ⁻¹' A) := by
    rw [hOut]
    by_cases hx : x₀ ∈ A <;> simp [hx, hS]
  rw [← inter_univ (π ⁻¹' A), ← union_compl_self S, inter_union_distrib_left,
    inter_comm (π ⁻¹' A) S, inter_comm (π ⁻¹' A) Sᶜ]
  exact hInMeas.union hOutMeas

/-- On each good component the fake leaves are given by the terminal unstable
coordinate. Unique intersections with the reference graph thus give a
measurable transverse projection. -/
theorem exists_measurable_projection_of_component_labels {X Y ι : Type*}
    [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y] [MeasurableEq Y] [Countable ι]
    (x₀ : X) (Comp : ι → Set X) (label : ι → X → Y)
    (hComp : ∀ i, MeasurableSet (Comp i)) (hLabel : ∀ i, Measurable (label i))
    {S R : Set X} (hS : MeasurableSet S) (hR : MeasurableSet R) (hRS : R ⊆ S)
    (hSC : S ⊆ ⋃ i, Comp i)
    (hUnique : ∀ x ∈ S, ∃! y, y ∈ R ∧ ∃ i, x ∈ Comp i ∧ y ∈ Comp i ∧ label i x = label i y) :
    ∃ π : X → X, Measurable π ∧ EqOn π id R ∧
      ∀ x ∈ S, π x ∈ R ∧ ∃ i, x ∈ Comp i ∧ π x ∈ Comp i ∧ label i x = label i (π x) := by
  let G : Set (X × X) := (S ×ˢ R) ∩
    ⋃ i, (Comp i ×ˢ Comp i) ∩ {p | label i p.1 = label i p.2}
  have hG : MeasurableSet G := (hS.prod hR).inter (MeasurableSet.iUnion (fun i =>
    ((hComp i).prod (hComp i)).inter (measurableSet_eq_fun ((hLabel i).comp measurable_fst)
      ((hLabel i).comp measurable_snd))))
  have hGS : G ⊆ S ×ˢ univ := inter_subset_left.trans (prod_mono_right (subset_univ R))
  have hMem (x y : X) (hx : x ∈ S) : (x, y) ∈ G ↔
      y ∈ R ∧ ∃ i, x ∈ Comp i ∧ y ∈ Comp i ∧ label i x = label i y := by
    simp only [G, mem_inter_iff, mem_prod, mem_iUnion, mem_ofPred_eq, hx, true_and, and_assoc]
  have hGUnique (x : X) (hx : x ∈ S) : ∃! y, (x, y) ∈ G := by
    obtain ⟨y, hy, hUniq⟩ := hUnique x hx
    exact ⟨y, (hMem x y hx).mpr hy, fun z hz => hUniq z ((hMem x z hx).mp hz)⟩
  obtain ⟨π, hπ, hπG, _⟩ := exists_measurable_projection_of_unique_graph x₀ hS hG hGS hGUnique
  have hRel (x : X) (hx : x ∈ S) := (hMem x (π x) hx).mp (hπG x hx)
  refine ⟨π, hπ, ?_, hRel⟩
  intro y hy
  have hyS := hRS hy
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hSC hyS)
  exact (hUnique y hyS).unique (hRel y hyS) ⟨hy, i, hi, hi, rfl⟩

/-- Pulling back a cell by the projection gives a saturated set in the form
required by (P8), provided the projection is constant on each whole leaf. -/
theorem exists_sUnion_of_saturated_preimage {X Y : Type*} (π : X → Y) (A : Set Y)
    (𝓛 : Set (Set X)) (hConst : ∀ L ∈ 𝓛, ∀ x ∈ L, ∀ y ∈ L, π x = π y) :
    ∃ 𝓛' ⊆ 𝓛, (⋃₀ 𝓛) ∩ π ⁻¹' A = ⋃₀ 𝓛' := by
  refine ⟨{L ∈ 𝓛 | (L ∩ π ⁻¹' A).Nonempty}, fun _ hL => hL.1, ?_⟩
  ext x
  constructor
  · rintro ⟨hx, hxA⟩
    obtain ⟨L, hL, hxL⟩ := mem_sUnion.mp hx
    exact mem_sUnion.mpr ⟨L, ⟨hL, x, hxL, hxA⟩, hxL⟩
  · intro hx
    obtain ⟨L, ⟨hL, y, hyL, hyA⟩, hxL⟩ := mem_sUnion.mp hx
    refine ⟨mem_sUnion.mpr ⟨L, hL, hxL⟩, ?_⟩
    change π x ∈ A
    rw [hConst L hL x hxL y hyL]
    exact hyA

/-- Construct one finite family of measurable saturated sets with the covering
condition on the reference transversal and the effective orbit bound (B2). -/
theorem exists_refined_sat_cells_with_sharp_bound {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] [StandardBorelSpace X]
    (κ : Measure X) [IsFiniteMeasure κ] [NullSingletonClass κ]
    {T : X → X} {L : ℝ≥0} (hT : LipschitzWith L T) (hL : 1 ≤ L)
    {δ τ w θ : ℝ} (hδ : δ ≤ Real.log L) (hθ : 0 < θ) (hθ₁ : θ ≤ 1)
    (n : ℕ) (hwidth : w * Real.exp (2 * Real.sqrt δ * n) ≤ Real.exp (-(δ * n)))
    {S R : Set X} (hS : MeasurableSet S) (hR : MeasurableSet R)
    (hRComp : IsCompact (closure R)) (hRMass : κ R ≠ 0) (hRS : R ⊆ S)
    (π : X → X) (hπ : Measurable π) (hπRef : EqOn π id R)
    (hAnchor : ∀ z ∈ S, dist z (π z) ≤ w)
    (hF3 : ∀ z ∈ S, ∀ k ≤ n, dist (T^[k] z) (T^[k] (π z)) ≤
      τ⁻¹ ^ 2 * Real.exp (2 * Real.sqrt δ * k) * dist z (π z)) :
    ∃ (N : ℕ) (A B : Fin N → Set X) (m : ℝ), 0 < m ∧
      (∀ i, MeasurableSet (A i)) ∧ (∀ i, A i ⊆ R) ∧ (∀ i, κ (A i) = ENNReal.ofReal m) ∧
      ENNReal.ofReal (1 - θ) * κ R ≤ κ (⋃ i, A i) ∧
      (∀ i, B i = S ∩ π ⁻¹' A i) ∧
      (∀ i, B i ∩ R = A i) ∧
      (∀ i, MeasurableSet (B i)) ∧ Pairwise (Function.onFun Disjoint B) ∧
      ∀ i, ∀ z ∈ B i, ∀ z' ∈ B i, ∀ k ≤ n,
        dist (T^[k] z) (T^[k] z') ≤ (2 * τ⁻¹ ^ 2 + 1) * Real.exp (-(δ * n)) := by
  have hL₀ : 0 < (L : ℝ) := zero_lt_one.trans_le (by exact_mod_cast hL)
  have hρ : 0 < ((L : ℝ) ^ (2 * n))⁻¹ := by positivity
  obtain ⟨N, A, m, hm, hA, hAR, hAd, hAm, hAdiam, hCover⟩ :=
    exists_equal_mass_small_cells κ hR hRComp hRMass hρ hθ hθ₁
  let B (i : Fin N) := S ∩ π ⁻¹' A i
  refine ⟨N, A, B, m, hm, hA, hAR, hAm, hCover, fun _ => rfl, ?_, ?_, ?_, ?_⟩
  · intro i
    ext x
    constructor
    · rintro ⟨⟨_, hx⟩, hR⟩
      simpa only [Set.mem_preimage, hπRef hR, id_eq] using hx
    · intro hx
      have hXR := hAR i hx
      refine ⟨⟨hRS hXR, ?_⟩, hXR⟩
      simpa only [Set.mem_preimage, hπRef hXR, id_eq] using hx
  · exact fun i => hS.inter (hπ (hA i))
  · intro i j hij
    exact ((hAd hij).preimage π).mono inter_subset_right inter_subset_right
  · intro i z hz z' hz' k hk
    exact sharp_iterate_dist_of_saturation hT hδ hL hk hwidth
      (hAdiam i _ hz.2 _ hz'.2) (hAnchor z hz.1) (hAnchor z' hz'.1)
      (hF3 z hz.1 k hk) (hF3 z' hz'.1 k hk)

end RenormalisationCLT.Pesin.Maldonado
