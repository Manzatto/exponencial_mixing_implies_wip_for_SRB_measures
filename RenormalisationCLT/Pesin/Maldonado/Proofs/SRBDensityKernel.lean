import RenormalisationCLT.Pesin.Maldonado.Proofs.SRBDensityCocycle

/-!
# Canonical reference kernels on unstable plaques

A measurable family of leaf volumes, a measurable choice of plaque base point,
and the backward Jacobian weight define a normalized reference kernel. The
measure it induces has the prescribed plaque marginal. Absolute continuity of
the original conditionals with respect to the leaf volumes then gives absolute
continuity of the original measure with respect to this reference measure.
-/

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado.SRBDensityAux

variable {A X : Type*} [MeasurableSpace A] [MeasurableSpace X]

theorem measurable_uncurry_backwardJacWeight {g : X → X} (hg : Measurable g)
    {φ : X → ℝ} (hφ : Measurable φ) :
    Measurable (Function.uncurry (backwardJacWeight g φ)) :=
  (ENNReal.measurable_ofReal.comp Real.continuous_exp.measurable).comp
    (Measurable.tsum fun n => ((hφ.comp (hg.iterate (n + 1))).comp measurable_fst).sub
      ((hφ.comp (hg.iterate (n + 1))).comp measurable_snd))

/-- Normalize the fibers of a kernel of positive finite mass. At other
indices use a fixed probability measure. -/
def normalizeReferenceKernel (K : Kernel A X) (x₀ : X) : Kernel A X := by
  classical
  refine ⟨fun a => if K a univ ≠ 0 ∧ K a univ ≠ ∞ then normalizeReference (K a)
    else Measure.dirac x₀, Measure.measurable_of_measurable_coe _ fun S hS => ?_⟩
  have hmass := K.measurable_coe MeasurableSet.univ
  have hgood : MeasurableSet {a | K a univ ≠ 0 ∧ K a univ ≠ ∞} :=
    (hmass (MeasurableSet.singleton 0)).compl.inter (hmass (MeasurableSet.singleton ∞)).compl
  simp only [_root_.smul_apply, smul_eq_mul, normalizeReference, apply_ite (fun m : Measure X => m S)]
  exact ((hmass.inv).mul (K.measurable_coe hS)).ite hgood measurable_const

@[simp]
theorem normalizeReferenceKernel_apply_of_mass (K : Kernel A X) (x₀ : X) (a : A)
    (hzero : K a univ ≠ 0) (htop : K a univ ≠ ∞) :
    normalizeReferenceKernel K x₀ a = normalizeReference (K a) := by
  classical
  change (if K a univ ≠ 0 ∧ K a univ ≠ ∞ then normalizeReference (K a)
    else Measure.dirac x₀) = _
  rw [ite_eq_left ⟨hzero, htop⟩]

instance (K : Kernel A X) (x₀ : X) : IsMarkovKernel (normalizeReferenceKernel K x₀) where
  isProbabilityMeasure a := by
    classical
    change IsProbabilityMeasure (if K a univ ≠ 0 ∧ K a univ ≠ ∞ then
      normalizeReference (K a) else Measure.dirac x₀)
    split_ifs with h
    · constructor
      rw [normalizeReference, _root_.smul_apply, smul_eq_mul,
        ENNReal.inv_mul_cancel h.1 h.2]
    · infer_instance

/-- The canonical Jacobian-weighted kernel attached to the measurable leaf
volumes `K` and the plaque representatives `base`. -/
def backwardReferenceKernel (K : Kernel A X) [IsSFiniteKernel K]
    (g : X → X) (φ : X → ℝ) (base : A → X) (x₀ : X) : Kernel A X :=
  normalizeReferenceKernel (K.withDensity fun a => backwardJacWeight g φ (base a)) x₀

instance (K : Kernel A X) [IsSFiniteKernel K] (g : X → X) (φ : X → ℝ)
    (base : A → X) (x₀ : X) : IsMarkovKernel (backwardReferenceKernel K g φ base x₀) :=
  inferInstanceAs (IsMarkovKernel (normalizeReferenceKernel _ _))

private theorem normalizeReferenceKernel_withDensity_apply (K : Kernel A X) [IsSFiniteKernel K]
    {w : A → X → ℝ≥0∞} (hw : Measurable (Function.uncurry w)) (x₀ : X) (a : A)
    (h₀ : ((K a).withDensity (w a)) univ ≠ 0)
    (htop : ((K a).withDensity (w a)) univ ≠ ∞) :
    normalizeReferenceKernel (K.withDensity w) x₀ a = normalizeReference ((K a).withDensity (w a)) := by
  have hK := Kernel.withDensity_apply K hw a
  have hmass := congrArg (fun ν : Measure X => ν univ) hK
  exact (normalizeReferenceKernel_apply_of_mass (K.withDensity w) x₀ a
    (hmass.symm ▸ h₀) (hmass.symm ▸ htop)).trans (congrArg normalizeReference hK)

private theorem measurable_uncurry_comp_left {w : X → X → ℝ≥0∞}
    (hw : Measurable (Function.uncurry w)) {base : A → X} (hb : Measurable base) :
    Measurable (Function.uncurry (fun a => w (base a))) := by
  have hbase : Measurable (fun p : A × X => (base p.1, p.2)) :=
    (hb.comp measurable_fst).prodMk measurable_snd
  exact hw.comp hbase

attribute [local irreducible] backwardJacWeight in
theorem backwardReferenceKernel_apply (K : Kernel A X) [IsSFiniteKernel K]
    {g : X → X} (hg : Measurable g) {φ : X → ℝ} (hφ : Measurable φ)
    {base : A → X} (hb : Measurable base) (x₀ : X) (a : A)
    (h₀ : ((K a).withDensity (backwardJacWeight g φ (base a))) univ ≠ 0)
    (htop : ((K a).withDensity (backwardJacWeight g φ (base a))) univ ≠ ∞) :
    backwardReferenceKernel K g φ base x₀ a =
      normalizeReference ((K a).withDensity (backwardJacWeight g φ (base a))) := by
  let w (i : A) := backwardJacWeight g φ (base i)
  have hf : Measurable (Function.uncurry w) :=
    measurable_uncurry_comp_left (measurable_uncurry_backwardJacWeight hg hφ) hb
  change normalizeReferenceKernel (K.withDensity w) x₀ a =
    normalizeReference ((K a).withDensity (w a))
  exact normalizeReferenceKernel_withDensity_apply K (w := w) hf x₀ a h₀ htop

/-- A positive finite plaque volume and an almost-everywhere upper bound on
its Jacobian weight give a positive finite normalizing constant. -/
theorem withDensity_backwardJacWeight_mass {g : X → X} (hg : Measurable g)
    {φ : X → ℝ} (hφ : Measurable φ) (x : X) (m : Measure X) (hm₀ : m univ ≠ 0)
    (hmtop : m univ ≠ ∞) {B : ℝ≥0∞} (hB : B ≠ ∞)
    (hbound : ∀ᵐ y ∂m, backwardJacWeight g φ x y ≤ B) :
    (m.withDensity (backwardJacWeight g φ x)) univ ≠ 0 ∧
      (m.withDensity (backwardJacWeight g φ x)) univ ≠ ∞ := by
  have hac : m ≪ m.withDensity (backwardJacWeight g φ x) :=
    withDensity_absolutelyContinuous' (measurable_backwardJacWeight hg hφ x).aemeasurable
      (Eventually.of_forall (backwardJacWeight_ne_zero g φ x))
  refine ⟨fun he => hm₀ (hac he), ?_⟩
  apply ne_top_of_le_ne_top (ENNReal.mul_ne_top hB hmtop)
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, ← lintegral_const]
  exact lintegral_mono_ae hbound

/-- Normalization at one plaque base point produces a density satisfying the
pointwise Jacobian formula at every pair of points on the plaque. -/
theorem normalizeReference_backwardJacWeight_hasDensity
    {g : X → X} (hg : Measurable g) {φ : X → ℝ} (hφ : Measurable φ)
    (m : Measure X) (W : Set X) (x : X)
    (hW : ∀ y ∈ W, ∀ z ∈ W, Summable (backwardLogJacTerm g φ y z)) (hx : x ∈ W) :
    ∃ ρ : X → ℝ≥0∞, normalizeReference (m.withDensity (backwardJacWeight g φ x)) =
        m.withDensity ρ ∧ ∀ y ∈ W, ∀ z ∈ W,
        ρ y = backwardJacWeight g φ z y * ρ z := by
  let c := ((m.withDensity (backwardJacWeight g φ x)) univ)⁻¹
  refine ⟨fun y => c * backwardJacWeight g φ x y, ?_, ?_⟩
  · unfold normalizeReference
    exact (withDensity_smul c (measurable_backwardJacWeight hg hφ x)).symm
  · intro y hy z hz
    change c * backwardJacWeight g φ x y =
      backwardJacWeight g φ z y * (c * backwardJacWeight g φ x z)
    rw [← backwardJacWeight_mul (hW x hx z hz) (hW z hz y hy)]
    ac_rfl

variable [StandardBorelSpace X] [Nonempty X]

open MeasurablePartition in
/-- If a Markov kernel is concentrated on the fibers of a partition index, it
is the conditional kernel of the measure it induces. -/
theorem condMeasure_of_fiber_kernel (P : MeasurablePartition X) (σ : Measure (ℕ → Bool))
    [IsFiniteMeasure σ] (K : Kernel (ℕ → Bool) X) [IsMarkovKernel K]
    (hK : ∀ᵐ a ∂σ, ∀ᵐ x ∂K a, P.index x = a) :
    let ν := K ∘ₘ σ
    ν.map P.index = σ ∧ ∀ᵐ x ∂ν, P.condMeasure ν x = K (P.index x) := by
  let ν := K ∘ₘ σ
  let j : X → (ℕ → Bool) × X := fun x => (P.index x, x)
  have hj : Measurable j := P.measurable_index.prodMk measurable_id
  have hconc : (j ∘ Prod.snd) =ᵐ[σ ⊗ₘ K] id := by
    change ∀ᵐ z ∂(σ ⊗ₘ K), (P.index z.2, z.2) = z
    apply (Measure.ae_compProd_iff ?_).2
    · filter_upwards [hK] with a ha
      filter_upwards [ha] with x hx
      simp [hx]
    · exact measurableSet_eq_fun (hj.comp measurable_snd) measurable_id
  have hgraph : ν.map j = σ ⊗ₘ K := by
    change (K ∘ₘ σ).map j = _
    rw [← Measure.snd_compProd, Measure.snd, Measure.map_map hj measurable_snd,
      Measure.map_congr hconc, Measure.map_id]
  have hfst : (ν.map j).fst = σ := by rw [hgraph, Measure.fst_compProd]
  have hfst' : (ν.map j).fst = ν.map P.index :=
    Measure.fst_map_prodMk P.measurable_index measurable_id
  have huniq : (ν.map j).condKernel =ᵐ[σ] K := by
    apply Kernel.ae_eq_of_compProd_eq
    calc
      _ = (ν.map j).fst ⊗ₘ (ν.map j).condKernel :=
        congrArg (fun σ' => σ' ⊗ₘ (ν.map j).condKernel) hfst.symm
      _ = ν.map j := (ν.map j).disintegrate (ν.map j).condKernel
      _ = _ := hgraph
  dsimp only
  refine ⟨hfst'.symm.trans hfst, ?_⟩
  have hm : ν.map P.index = σ := hfst'.symm.trans hfst
  exact ae_of_ae_map P.measurable_index.aemeasurable
    ((congrArg (fun σ' => (ν.map j).condKernel =ᵐ[σ'] K) hm).mpr huniq)

/-- The canonical reference with the plaque marginal of `μ` has the normalized
Jacobian densities, and `μ` is absolutely continuous with respect to it. -/
theorem exists_backwardReferenceMeasure (P : MeasurablePartition X) (μ : Measure X)
    [IsFiniteMeasure μ] (K : Kernel (ℕ → Bool) X) [IsSFiniteKernel K]
    {g : X → X} (hg : Measurable g) {φ : X → ℝ} (hφ : Measurable φ)
    {base : (ℕ → Bool) → X} (hb : Measurable base) (x₀ : X)
    (hK : ∀ᵐ a ∂μ.map P.index, let weighted := (K a).withDensity (backwardJacWeight g φ (base a))
      weighted univ ≠ 0 ∧ weighted univ ≠ ∞ ∧ ∀ᵐ x ∂K a, P.index x = a)
    (hAC : ∀ᵐ x ∂μ, P.condMeasure μ x ≪ K (P.index x)) :
    ∃ ν : Measure X, ∃ _ : IsFiniteMeasure ν, μ ≪ ν ∧ μ.map P.index = ν.map P.index ∧
      ∀ᵐ x ∂μ, P.condMeasure ν x = normalizeReference
        ((K (P.index x)).withDensity (backwardJacWeight g φ (base (P.index x)))) := by
  let σ := μ.map P.index
  let R := backwardReferenceKernel K g φ base x₀
  let ν := R ∘ₘ σ
  have hR : ∀ᵐ a ∂σ, R a = normalizeReference
      ((K a).withDensity (backwardJacWeight g φ (base a))) :=
    hK.mono fun a ha => backwardReferenceKernel_apply K hg hφ hb x₀ a ha.1 ha.2.1
  have hK_ac : ∀ᵐ a ∂σ, K a ≪ R a := by
    filter_upwards [hK, hR] with a ha hr
    have hf := measurable_backwardJacWeight hg hφ (base a)
    have hf₀ : ∀ᵐ y ∂K a, backwardJacWeight g φ (base a) y ≠ 0 :=
      Eventually.of_forall (backwardJacWeight_ne_zero g φ (base a))
    rw [hr, normalizeReference]
    refine (withDensity_absolutelyContinuous' hf.aemeasurable hf₀).trans ?_
    exact Measure.absolutelyContinuous_smul (ENNReal.inv_ne_zero.mpr ha.2.1)
  have hR_support : ∀ᵐ a ∂σ, ∀ᵐ x ∂R a, P.index x = a := by
    filter_upwards [hK, hR] with a ha hr
    have hac : R a ≪ K a := by
      rw [hr, normalizeReference]
      exact Measure.AbsolutelyContinuous.trans Measure.smul_absolutelyContinuous
        (withDensity_absolutelyContinuous _ _)
    exact hac.ae_le ha.2.2
  have hμν : μ ≪ ν := by
    refine Measure.AbsolutelyContinuous.mk fun S hS hνS => ?_
    have hS_R : ∀ᵐ a ∂σ, R a S = 0 := by
      apply (lintegral_eq_zero_iff (R.measurable_coe hS)).mp
      rwa [← Measure.bind_apply hS R.aemeasurable]
    have hS_K : ∀ᵐ a ∂σ, K a S = 0 := by
      filter_upwards [hK_ac, hS_R] with a hac hz
      exact hac hz
    rw [← P.lintegral_condMeasure_apply μ hS]
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [hAC, ae_of_ae_map P.measurable_index.aemeasurable hS_K] with x hx hz
    exact hx hz
  obtain ⟨hm, hc⟩ := condMeasure_of_fiber_kernel P σ R hR_support
  refine ⟨ν, inferInstance, hμν, hm.symm, ?_⟩
  filter_upwards [hμν.ae_le hc, ae_of_ae_map P.measurable_index.aemeasurable hR] with x hx hr
  exact hx.trans hr

end RenormalisationCLT.Pesin.Maldonado.SRBDensityAux
