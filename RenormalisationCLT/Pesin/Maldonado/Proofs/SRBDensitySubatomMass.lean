import RenormalisationCLT.Pesin.Defs.SRB
import Mathlib.MeasureTheory.Measure.Comap
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Probability.Kernel.MeasurableLIntegral

/-! Positive conditional mass of cuts that are neighborhoods inside a leaf. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology ProbabilityTheory

noncomputable section

namespace RenormalisationCLT.Pesin.MeasurablePartition

variable {X : Type*} [MeasurableSpace X]

/-- A measurable cut which contains a neighborhood of almost every point in
leaf parameters has positive mass for almost every point in the original
measure carried by the leaf. -/
theorem ae_atom_pos_of_ae_param_nhds {V : Type*} [TopologicalSpace V]
    [HereditarilyLindelofSpace V] [MeasurableSpace V] {f : V → X} (hf : MeasurableEmbedding f)
    (Q : MeasurablePartition X) (ν : Measure X) (hν : ∀ᵐ y ∂ν, y ∈ range f)
    (hN : ∀ᵐ v ∂(ν.comap f), f ⁻¹' (Q.atom (f v)) ∈ 𝓝 v) :
    ∀ᵐ y ∂ν, 0 < ν (Q.atom y) := by
  have hInner : ∀ᵐ v ∂(ν.comap f), 0 < ν (Q.atom (f v)) := by
    filter_upwards [Measure.support_mem_ae (μ := ν.comap f), hN] with v hv hV
    have hM : MeasurableSet (Q.atom (f v)) :=
      measurableSet_eq_fun Q.measurable_index measurable_const
    have hPos := (Measure.mem_support_iff_forall v).mp hv _ hV
    rw [Measure.comap_preimage f ν hf.injective hf.measurable
      (fun _ hs => (hf.measurableSet_image.mpr hs).nullMeasurableSet) hM] at hPos
    exact hPos.trans_le (measure_mono inter_subset_left)
  rw [ae_iff] at hInner hν ⊢
  have hNull : ν (f '' {v | ¬0 < ν (Q.atom (f v))}) = 0 :=
    Measure.measure_image_eq_zero_of_comap_eq_zero f ν hf.injective
      (fun _ hs => (hf.measurableSet_image.mpr hs).nullMeasurableSet) hInner
  refine measure_mono_null (t := (range f)ᶜ ∪ f '' {v | ¬0 < ν (Q.atom (f v))}) ?_
    (measure_union_null hν hNull)
  intro y hy
  by_cases hr : y ∈ range f
  · obtain ⟨v, rfl⟩ := hr
    exact Or.inr ⟨v, hy, rfl⟩
  · exact Or.inl hr

variable [StandardBorelSpace X] [Nonempty X]

/-- If a finer cut has positive mass at almost every point of almost every
coarse conditional, it has positive conditional mass at almost every base
point. The coarse conditional is constant on its partition atom. -/
theorem ae_condMeasure_atom_pos_of_ae_condMeasure
    (P Q : MeasurablePartition X) (μ : Measure X) [IsFiniteMeasure μ]
    (hPos : ∀ᵐ x ∂μ, ∀ᵐ y ∂(P.condMeasure μ x), 0 < P.condMeasure μ x (Q.atom y)) :
    ∀ᵐ x ∂μ, 0 < P.condMeasure μ x (Q.atom x) := by
  let A := ℕ → Bool
  let π (x : X) : A × X := (P.index x, x)
  have hπ : Measurable π := P.measurable_index.prodMk measurable_id
  let joint := μ.map π
  let κ := joint.condKernel
  let S : Set (A × X) := {ay | 0 < κ ay.1 (Q.atom ay.2)}
  have hSet : MeasurableSet {p : (A × X) × X | Q.index p.2 = Q.index p.1.2} :=
    measurableSet_eq_fun (Q.measurable_index.comp measurable_snd)
      (Q.measurable_index.comp (measurable_snd.comp measurable_fst))
  have hMeas : MeasurableSet S := by
    apply measurableSet_lt measurable_const
    exact Kernel.measurable_kernel_prodMk_left
      (κ := κ.comap Prod.fst measurable_fst) hSet
  have hFst : joint.fst = μ.map P.index := Measure.fst_map_prodMk P.measurable_index measurable_id
  have hOuter : MeasurableSet {a : A | ∀ᵐ y ∂κ a, (a, y) ∈ S} := by
    simp_rw [ae_iff]
    exact measurableSet_eq_fun (Kernel.measurable_kernel_prodMk_left (κ := κ) hMeas.compl)
      measurable_const
  have hAE : ∀ᵐ ay ∂joint, ay ∈ S := by
    rw [← joint.disintegrate κ]
    apply (Measure.ae_compProd_iff hMeas).mpr
    change ∀ᵐ a ∂joint.fst, ∀ᵐ y ∂κ a, (a, y) ∈ S
    rw [hFst, ae_map_iff P.measurable_index.aemeasurable hOuter]
    exact hPos
  exact ae_of_ae_map hπ.aemeasurable hAE

/-- If the second partition contains neighborhoods in measurable leaf
parameters, the common cuts have positive mass in the first disintegration.
The parametrization may be chosen separately for each conditional. -/
theorem ae_condMeasure_inter_atom_pos_of_ae_param_nhds
    {V : Type*} [TopologicalSpace V] [HereditarilyLindelofSpace V] [MeasurableSpace V]
    (P Q : MeasurablePartition X) (μ : Measure X) [IsFiniteMeasure μ]
    (hParam : ∀ᵐ x ∂μ, ∃ f : V → X, MeasurableEmbedding f ∧
      (∀ᵐ y ∂(P.condMeasure μ x), y ∈ range f) ∧
      ∀ᵐ v ∂((P.condMeasure μ x).comap f), f ⁻¹' (Q.atom (f v)) ∈ 𝓝 v) :
    ∀ᵐ x ∂μ, 0 < P.condMeasure μ x (P.atom x ∩ Q.atom x) := by
  have hCond : ∀ᵐ x ∂μ, ∀ᵐ y ∂(P.condMeasure μ x), 0 < P.condMeasure μ x (Q.atom y) := by
    filter_upwards [hParam] with x hx
    obtain ⟨f, hf, hCover, hN⟩ := hx
    exact ae_atom_pos_of_ae_param_nhds hf Q (P.condMeasure μ x) hCover hN
  filter_upwards [P.ae_condMeasure_atom_pos_of_ae_condMeasure Q μ hCond,
    P.ae_condMeasure_mem_atom μ] with x hx hSupport
  have hM : MeasurableSet (Q.atom x) := measurableSet_eq_fun Q.measurable_index measurable_const
  rw [inter_comm, ← Measure.restrict_apply hM, Measure.restrict_eq_self_of_ae_mem hSupport]
  exact hx

end RenormalisationCLT.Pesin.MeasurablePartition
