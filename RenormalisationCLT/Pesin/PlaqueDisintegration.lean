import RenormalisationCLT.Pesin.VolumeConditionals

/-!
# Disintegration in measurable product coordinates

A measure dominated by a product measure in a plaque box has conditional measures dominated
by the images of the reference leaf measures in that box.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal ProbabilityTheory

noncomputable section

namespace RenormalisationCLT.Pesin.MeasurablePartition

section Index

variable {X A : Type*} [MeasurableSpace X] [MeasurableSpace A]
  [MeasurableSpace.CountablyGenerated A] [MeasurableSpace.SeparatesPoints A]

/-- The partition into fibers of a measurable map into a countably generated
measurable space that separates points. -/
def ofIndex {f : X → A} (hf : Measurable f) : MeasurablePartition X where
  gen n := f ⁻¹' MeasurableSpace.natGeneratingSequence A n
  measurableSet_gen n := hf (MeasurableSpace.measurableSet_natGeneratingSequence n)

theorem index_ofIndex {f : X → A} (hf : Measurable f) (x : X) :
    (ofIndex hf).index x = MeasurableSpace.mapNatBool A (f x) := rfl

theorem atom_ofIndex {f : X → A} (hf : Measurable f) (x : X) :
    (ofIndex hf).atom x = f ⁻¹' {f x} := by
  ext y
  change (ofIndex hf).index y = (ofIndex hf).index x ↔ f y = f x
  rw [index_ofIndex, index_ofIndex]
  exact (MeasurableSpace.injective_mapNatBool A).eq_iff

end Index

/-- The restriction to a measurable union of plaques disintegrates over a
measurable plaque index. Each conditional is carried by its fiber almost
everywhere for the quotient measure. -/
theorem exists_index_disintegration {M A : Type*} [MeasurableSpace M] [MeasurableSpace A]
    [StandardBorelSpace M] [Nonempty M] [StandardBorelSpace A]
    (μ : Measure M) [IsFiniteMeasure μ] {S : Set M} (hS : MeasurableSet S)
    {idx : M → A} (hidx : Measurable idx) :
    ∃ κ : Kernel A M, IsMarkovKernel κ ∧
      (∀ᵐ a ∂(μ.restrict S).map idx, ∀ᵐ y ∂κ a, y ∈ S ∧ idx y = a) ∧
      ∀ D, MeasurableSet D → μ (D ∩ S) = ∫⁻ a, κ a D ∂(μ.restrict S).map idx := by
  let ν := μ.restrict S
  let joint := ν.map (fun y => (idx y, y))
  have hmap : Measurable (fun y => (idx y, y)) := hidx.prodMk measurable_id
  have hfst : joint.fst = ν.map idx := Measure.fst_map_prodMk hidx measurable_id
  have hsnd : joint.snd = ν := by
    change (ν.map fun y => (idx y, id y)).snd = ν
    rw [Measure.snd_map_prodMk hidx measurable_id, Measure.map_id]
  have hgraph : ∀ᵐ p ∂joint, p.2 ∈ S ∧ idx p.2 = p.1 := by
    have hMeas : MeasurableSet {p : A × M | p.2 ∈ S ∧ idx p.2 = p.1} :=
      (measurable_snd hS).inter (measurableSet_eq_fun (hidx.comp measurable_snd) measurable_fst)
    exact (ae_map_iff hmap.aemeasurable hMeas).mpr
      ((ae_restrict_mem hS).mono fun _ hy => ⟨hy, rfl⟩)
  rw [← joint.disintegrate joint.condKernel, hfst] at hgraph
  refine ⟨joint.condKernel, inferInstance, Measure.ae_ae_of_ae_compProd hgraph, ?_⟩
  intro D hD
  rw [← hfst]
  calc
    μ (D ∩ S) = joint.snd D := by rw [hsnd, Measure.restrict_apply hD]
    _ = joint (univ ×ˢ D) := by rw [univ_prod, ← Measure.snd_apply hD]
    _ = ∫⁻ a, joint.condKernel a D ∂joint.fst := by
      simpa only [Measure.restrict_univ] using
        (Measure.setLIntegral_condKernel_eq_measure_prod (ρ := joint) MeasurableSet.univ hD).symm

variable {M A U : Type*} [MeasurableSpace M] [MeasurableSpace A] [MeasurableSpace U]
  [StandardBorelSpace M] [Nonempty M] [Nonempty A]

/-- A product reference measure disintegrates along the first coordinate of a plaque chart.
The same reference measures dominate the conditionals of every measure absolutely continuous
with respect to that product reference. -/
theorem ae_condMeasure_absolutelyContinuous_of_map_prod (P : MeasurablePartition M)
    (θ : Measure A) [IsFiniteMeasure θ] (ν : Measure U) [IsProbabilityMeasure ν]
    {φ : A × U → M} (hφ : Measurable φ)
    {key : A → (ℕ → Bool)} (hkey : MeasurableEmbedding key)
    {S : Set M} (hS : MeasurableSet S)
    (hindex : ∀ a b, φ (a, b) ∈ S → P.index (φ (a, b)) = key a)
    {μ : Measure M} [IsFiniteMeasure μ] (hμ : μ ≪ (θ.prod ν).map φ)
    (hμS : ∀ᵐ x ∂μ, x ∈ S) :
    ∀ᵐ x ∂μ, P.condMeasure μ x ≪ ν.map (fun b => φ (hkey.invFun (P.index x), b)) := by
  classical
  let g := fun x : M => (P.index x, x)
  have hg : Measurable g := P.measurable_index.prodMk measurable_id
  let K₀ : Kernel A M := (Kernel.id ×ₖ Kernel.const A ν).map φ
  let K : Kernel (ℕ → Bool) M := K₀.comap (hkey.invFun) hkey.measurable_invFun
  have hK (a : ℕ → Bool) : K a = ν.map (fun b => φ (hkey.invFun a, b)) := by
    rw [show K a = K₀ (hkey.invFun a) from Kernel.comap_apply _ _ _]
    dsimp only [K₀]
    rw [Kernel.map_apply _ hφ, Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply,
      Measure.dirac_prod, Measure.map_map hφ measurable_prodMk_left]
    rfl
  have hKkey (a : A) : K (key a) = ν.map (fun b => φ (a, b)) := by
    rw [hK, hkey.leftInverse_invFun a]
  let F := fun p : A × U => (key p.1, φ p)
  have hF : Measurable F := (hkey.measurable.comp measurable_fst).prodMk hφ
  have hdis : (θ.map key) ⊗ₘ K = (θ.prod ν).map F := by
    ext s hs
    rw [Measure.compProd_apply hs,
      lintegral_map (Kernel.measurable_kernel_prodMk_left (κ := K) hs) hkey.measurable,
      Measure.map_apply hF hs, Measure.prod_apply (hF hs)]
    congr 1
    funext a
    have hslice : Measurable (fun b : U => φ (a, b)) := hφ.comp measurable_prodMk_left
    rw [hKkey, Measure.map_apply hslice (measurable_prodMk_left hs)]
    rfl
  let joint := μ.map g
  have hfst : joint.fst = μ.map P.index :=
    Measure.fst_map_prodMk P.measurable_index measurable_id
  have hJ : joint ≪ (θ.map key) ⊗ₘ K := by
    rw [hdis]
    apply Measure.AbsolutelyContinuous.mk
    intro s hs hzero
    rw [Measure.map_apply hF hs] at hzero
    change (μ.map g) s = 0
    rw [Measure.map_apply hg hs, ← Measure.restrict_eq_self_of_ae_mem hμS,
      Measure.restrict_apply (hg hs)]
    apply hμ
    rw [Measure.map_apply hφ ((hg hs).inter hS)]
    refine measure_mono_null ?_ hzero
    intro p hp
    change g (φ p) ∈ s ∧ φ p ∈ S at hp
    change F p ∈ s
    simpa [F, g, hindex p.1 p.2 hp.2] using hp.1
  rw [← joint.disintegrate joint.condKernel] at hJ
  have hcond := hJ.kernel_of_compProd
  rw [hfst] at hcond
  have hcond' := ae_of_ae_map P.measurable_index.aemeasurable hcond
  filter_upwards [hcond'] with x hx
  exact (hK (P.index x)) ▸ hx

end RenormalisationCLT.Pesin.MeasurablePartition
namespace RenormalisationCLT.Pesin

/-- Absolute continuity of the transverse maps between slices implies domination of the
coordinate volume by the product reference carried by the plaques. -/
theorem absolutelyContinuous_prod_map_of_transverse
    {A U V : Type*} [MeasurableSpace A] [MeasurableSpace U] [MeasurableSpace V]
    (θ : Measure A) (ν : Measure U) (κ : Measure V)
    [SFinite θ] [SFinite ν] [SFinite κ]
    {H : A × U → V} (hH : Measurable H)
    (htransverse : ∀ᵐ u ∂ν, κ ≪ θ.map (fun a => H (a, u))) :
    ν.prod κ ≪ (θ.prod ν).map (fun p => (p.2, H p)) := by
  let F := fun p : A × U => (p.2, H p)
  have hF : Measurable F := measurable_snd.prodMk hH
  apply Measure.AbsolutelyContinuous.mk
  intro s hs h
  rw [Measure.map_apply hF hs, Measure.prod_apply_symm (hF hs)] at h
  have hsections := (lintegral_eq_zero_iff
    (measurable_measure_prodMk_right (μ := θ) (hF hs))).1 h
  rw [Measure.prod_apply hs]
  apply lintegral_eq_zero_iff (measurable_measure_prodMk_left hs) |>.2
  filter_upwards [hsections, htransverse] with u hzero hAC
  apply hAC
  have huv : Measurable (fun a : A => H (a, u)) := hH.comp measurable_prodMk_right
  rw [Measure.map_apply huv (measurable_prodMk_left hs)]
  exact hzero

end RenormalisationCLT.Pesin
