import RenormalisationCLT.Basic
import RenormalisationCLT.Section2EM
import RenormalisationCLT.Pesin.Defs.Unstable
import RenormalisationCLT.Pesin.Oseledets.Spectrum
import Mathlib.Probability.Kernel.Disintegration.Integral

/-!
# Measurable partitions, conditional measures and SRB measures (Definitions 1.1 and 5.5)

* `MeasurablePartition M` : a measurable partition in the sense of Rokhlin, presented by a
  countable family of measurable sets `gen n` generating it: the element (atom) containing `x` is
  `atom x = {y ; ∀ n, (y ∈ gen n ↔ x ∈ gen n)}`.  Every measurable partition of a Lebesgue space is,
  mod `0`, of this form, and conversely.  A partition of a full-measure set `X` is the same, mod
  `0`, as a partition of `M` (add `Xᶜ` as one atom), so we partition `M`.

* `MeasurablePartition.condMeasure P μ x` : the conditional measure `μ_{W(x)}`.  With the index
  map `π x = (𝟙_{gen n}(x))ₙ : M → (ℕ → Bool)`, it is the regular conditional distribution of the
  identity given `π`, evaluated at `π x`: Mathlib's `Measure.condKernel` of the joint law
  `(π, id)_* μ` on `(ℕ → Bool) × M`.  This is Rokhlin's disintegration: for μ-a.e. `x` it is a
  probability carried by `atom x`, `μ = ∫ μ_{W(x)} dμ(x)`, and it is unique mod `0`
  (Mathlib's uniqueness of the conditional kernel).  `M` is standard Borel (compact metric),
  an instance found automatically.

* `IsSubordinate T μ L P` : `P` is subordinate to the unstable manifolds: for μ-a.e. `x`,
  `L x` parametrises `W^u(x)`, `atom x ⊆ W^u(x)`, and `atom x` contains an intrinsic neighbourhood
  of `x` in `W^u(x)`.

* `IsSRB I T μ` : Definition 1.1, in the "for some subordinate partition" form: `μ` has a
  positive exponent, and for some family of unstable leaves and some subordinate partition,
  `μ_{W(x)} ≪ m^u_x` for μ-a.e. `x`.  (By Ledrappier–Young this does not depend on the
  partition; that fact is not used.)

The construction of `SRBMeasure` from an SRB measure is in
`Pesin/Maldonado/Bridge.lean`.
-/

open Set Filter Topology Manifold MeasureTheory ProbabilityTheory Bundle
open scoped ContDiff ENNReal

noncomputable section

namespace RenormalisationCLT.Pesin

/-! ## Measurable partitions and Rokhlin disintegration -/

/-- A measurable partition of `M`, given by a countable generating family of measurable sets. -/
structure MeasurablePartition (M : Type*) [MeasurableSpace M] where
  gen : ℕ → Set M
  measurableSet_gen : ∀ n, MeasurableSet (gen n)

namespace MeasurablePartition

variable {M : Type*} [MeasurableSpace M] (P : MeasurablePartition M)

open Classical in
/-- The index map `π x = (𝟙_{gen n}(x))ₙ`; the atoms of `P` are its fibres. -/
def index (x : M) : ℕ → Bool := fun n => decide (x ∈ P.gen n)

theorem measurable_index : Measurable P.index := by
  classical
  apply Measurable.of_eval
  intro n
  have h : (fun x => P.index x n) = (P.gen n).piecewise (fun _ => true) (fun _ => false) := by
    funext x
    by_cases hx : x ∈ P.gen n <;> simp [index, Set.piecewise, hx]
  rw [h]
  exact measurable_const.piecewise (P.measurableSet_gen n) measurable_const

/-- The element `W(x)` of the partition containing `x`. -/
def atom (x : M) : Set M := {y | P.index y = P.index x}

theorem mem_atom_self (x : M) : x ∈ P.atom x := rfl

theorem atom_eq_iff (x y : M) : P.atom x = P.atom y ↔ P.index x = P.index y := by
  constructor
  · intro h
    have : x ∈ P.atom y := h ▸ P.mem_atom_self x
    exact this
  · intro h; ext z; simp [atom, h]

variable [StandardBorelSpace M] [Nonempty M]

/-- The conditional measure `μ_{W(x)}` of `μ` on the atom `W(x)` (Rokhlin disintegration),
as the conditional kernel of `(π, id)_* μ` evaluated at `π x`. -/
def condMeasure (μ : Measure M) [IsFiniteMeasure μ] (x : M) : Measure M :=
  (μ.map fun y => (P.index y, y)).condKernel (P.index x)

/-- Integrating the conditional measures over the base points recovers the original measure. -/
theorem lintegral_condMeasure_apply (μ : Measure M) [IsFiniteMeasure μ]
    {s : Set M} (hs : MeasurableSet s) :
    (∫⁻ x, P.condMeasure μ x s ∂μ) = μ s := by
  let joint := μ.map fun y => (P.index y, y)
  have hfst : joint.fst = μ.map P.index :=
    Measure.fst_map_prodMk P.measurable_index measurable_id
  have hsnd : joint.snd = μ := by
    simpa [joint] using (Measure.snd_map_prodMk (μ := μ) P.measurable_index measurable_id)
  change (∫⁻ x, joint.condKernel (P.index x) s ∂μ) = μ s
  rw [← lintegral_map (joint.condKernel.measurable_coe hs) P.measurable_index, ← hfst]
  calc
    (∫⁻ a, joint.condKernel a s ∂joint.fst) = joint (univ ×ˢ s) := by
      simpa only [Measure.restrict_univ] using
        (Measure.setLIntegral_condKernel_eq_measure_prod (ρ := joint) MeasurableSet.univ hs)
    _ = μ s := by rw [univ_prod, ← Measure.snd_apply hs, hsnd]

/-- For almost every base point, the conditional measure is carried by its partition atom. -/
theorem ae_condMeasure_mem_atom (μ : Measure M) [IsFiniteMeasure μ] :
    ∀ᵐ x ∂μ, ∀ᵐ y ∂(P.condMeasure μ x), y ∈ P.atom x := by
  let joint := μ.map fun y => (P.index y, y)
  have hfst : joint.fst = μ.map P.index :=
    Measure.fst_map_prodMk P.measurable_index measurable_id
  have hgraph : ∀ᵐ p ∂joint, P.index p.2 = p.1 := by
    exact (ae_map_iff (P.measurable_index.prodMk measurable_id).aemeasurable
      (measurableSet_eq_fun (P.measurable_index.comp measurable_snd) measurable_fst)).2
      (Eventually.of_forall fun _ => rfl)
  rw [← joint.disintegrate joint.condKernel] at hgraph
  have hsections := Measure.ae_ae_of_ae_compProd hgraph
  rw [hfst] at hsections
  exact ae_of_ae_map P.measurable_index.aemeasurable hsections

end MeasurablePartition

/-! ## Subordinate partitions and SRB measures -/

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun (x : M) ↦ TangentSpace I x)]
  [MeasurableSpace M]

/-- **Definition 5.5** (subordinate partition).  The measurable partition `P` is subordinate to the
unstable manifolds (whose immersed structure is given by the leaves `L x`) if for μ-a.e. `x`:
`L x` is the global unstable manifold of `x`, `W(x) ⊆ W^u(x)`, and `W(x)` contains a
neighbourhood of `x` in the intrinsic topology of `W^u(x)`. -/
def IsSubordinate {β : ℝ} (T : M ≃ₜ M) (μ : Measure M) (L : M → ImmersedLeaf I M β)
    (P : MeasurablePartition M) : Prop :=
  ∀ᵐ x ∂μ, IsUnstableLeaf I M T x (L x) ∧ P.atom x ⊆ globalUnstable T x ∧
    (L x).IsIntrinsicNhd (P.atom x)

variable [BorelSpace M] [CompactSpace M] [ConnectedSpace M]

/-- **Definition 1.1** (SRB measure), "for some subordinate partition" form: `μ` has a positive
Lyapunov exponent, and for some family `L` of unstable leaves and some measurable partition `P`
subordinate to the unstable manifolds, the conditional measures satisfy `μ_{W(x)} ≪ m^u_x` for
μ-a.e. `x`.  The Hölder exponent `β` of the leaves is that of `T`. -/
def IsSRB (β : ℝ) (T : M ≃ₜ M) (μ : Measure M) [IsFiniteMeasure μ] : Prop :=
  HasPositiveExponent I T μ ∧
    ∃ (L : M → ImmersedLeaf I M β) (P : MeasurablePartition M),
      IsSubordinate I T μ L P ∧ ∀ᵐ x ∂μ, P.condMeasure μ x ≪ (L x).volume

omit [RiemannianBundle (fun (x : M) ↦ TangentSpace I x)] in
/-- Absolute continuity of the conditionals on positive-dimensional leaves implies that the
base measure has no atoms. -/
theorem nullSingletons_of_leaf_conditionals {β : ℝ} (μ : Measure M) [IsFiniteMeasure μ]
    (L : M → ImmersedLeaf I M β) (P : MeasurablePartition M)
    (hdim : ∀ᵐ x ∂μ, 0 < (L x).dim)
    (hac : ∀ᵐ x ∂μ, P.condMeasure μ x ≪ (L x).volume) (z : M) : μ {z} = 0 := by
  have hzero : (fun x => P.condMeasure μ x {z}) =ᵐ[μ] fun _ => 0 := by
    filter_upwards [hdim, hac] with x hx habs
    apply habs
    unfold ImmersedLeaf.volume
    rw [Measure.restrict_apply (MeasurableSet.singleton z)]
    have := Measure.nullSingletonClass_hausdorff M (d := ((L x).dim : ℝ))
      (by exact_mod_cast hx)
    exact measure_mono_null inter_subset_left (measure_singleton z)
  rw [← P.lintegral_condMeasure_apply μ (MeasurableSet.singleton z),
    lintegral_congr_ae hzero, lintegral_zero]

/-! ## The bridge to `RenormalisationCLT.Basic` -/

variable {I}

omit [CompactSpace M] [ConnectedSpace M] in
/-- Compact Pesin blocks defined for small parameters give the measurable blocks used by the
probabilistic argument. The extended family takes the empty set outside the parameter range. -/
theorem exists_pesinData_of_compact_blocks {β : ℝ} (T : M ≃ₜ M) (μ : Measure M)
    (L : M → ImmersedLeaf I M β) {lam τ₀ : ℝ} (hlam : 0 < lam) (hτ₀ : 0 < τ₀)
    (P : ℝ → Set M) (ξ C : ℝ → ℝ)
    (hblock : ∀ τ ∈ Ioo 0 τ₀, IsCompact (P τ) ∧ 0 < ξ τ)
    (hanti : ∀ τ τ', 0 < τ' → τ' < τ → τ < τ₀ → P τ ⊆ P τ')
    (hlim : Tendsto (fun τ => μ (P τ)) (𝓝[>] 0) (𝓝 1))
    (hback : ∀ τ ∈ Ioo 0 τ₀, ∀ x ∈ P τ, ∀ y ∈ (L x).ball (ξ τ), ∀ i : ℕ,
      dist (T.symm^[i] x) (T.symm^[i] y) ≤ C τ * Real.exp (-lam * i / 2)) :
    ∃ D : PesinData T μ, ∀ x r, D.Wu x r = (L x).ball r := by
  classical
  let P' (τ : ℝ) := if τ ∈ Ioo 0 τ₀ then P τ else ∅
  let ξ' (τ : ℝ) := if τ ∈ Ioo 0 τ₀ then ξ τ else 1
  refine ⟨{
    Wu := fun x r => (L x).ball r
    Wu_mono := fun x _ _ h => (L x).ball_mono h
    P := P'
    P_meas := ?_
    P_anti := ?_
    P_tendsto := ?_
    ξ := ξ'
    ξ_pos := ?_
    C := C
    lam := lam
    lam_pos := hlam
    backward := ?_
  }, fun _ _ => rfl⟩
  · intro τ
    by_cases hτ : τ ∈ Ioo 0 τ₀
    · simpa only [P', ite_eq_left hτ] using (hblock τ hτ).1.isClosed.measurableSet
    · simp only [P', ite_eq_right hτ, MeasurableSet.empty]
  · intro τ τ' hτ' hlt
    by_cases hτ : τ ∈ Ioo 0 τ₀
    · have hτ'' : τ' ∈ Ioo 0 τ₀ := ⟨hτ', hlt.trans hτ.2⟩
      simpa only [P', ite_eq_left hτ, ite_eq_left hτ''] using hanti τ τ' hτ' hlt hτ.2
    · simp only [P', ite_eq_right hτ, empty_subset]
  · refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hτ₀)] with τ hlo hhi
    simp only [P', ite_eq_left (show τ ∈ Ioo 0 τ₀ from ⟨hlo, hhi⟩)]
  · intro τ _
    by_cases hτ : τ ∈ Ioo 0 τ₀
    · simpa only [ξ', ite_eq_left hτ] using (hblock τ hτ).2
    · simp only [ξ', ite_eq_right hτ, zero_lt_one]
  · intro τ _ x hxp
    by_cases hτ : τ ∈ Ioo 0 τ₀
    · simpa only [ξ', ite_eq_left hτ] using
        hback τ hτ x (by simpa only [P', ite_eq_left hτ] using hxp)
    · simp only [P', ite_eq_right hτ, mem_empty_iff_false] at hxp

end RenormalisationCLT.Pesin
