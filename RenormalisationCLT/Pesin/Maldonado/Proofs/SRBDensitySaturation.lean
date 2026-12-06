import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.MeasurableLIntegral
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.MeasureTheory.Measure.GiryMonad
import RenormalisationCLT.Pesin.Maldonado.Proofs.SRBDensityPartition

/-! Obtain a Borel invariant union of leaves from a recurrent seed foliation. -/

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory

namespace RenormalisationCLT.Pesin.Maldonado.SRBDensityAux

variable {X A : Type*} [MeasurableSpace X] [MeasurableSpace A]

omit [MeasurableSpace A] in
/-- A point found by the forward exhaustion of the increasing partition
shares a past marked seed label with the base point. -/
theorem ae_exists_common_past_seed
    (P : MeasurablePartition X) (e : X ≃ᵐ X) {μ : Measure X}
    (he : MeasurePreserving e μ μ) (U : Set X) (idx : X → A) (L : X → Set X)
    (hSeed : ∀ x ∈ U, ∀ y ∈ P.atom x, y ∈ U ∧ idx x = idx y)
    (hVisit : ∀ᵐ x ∂μ, ∃ n : ℕ, (⇑e.symm)^[n] x ∈ U)
    (hExhaust : let J := P.backwardJoin e
      ∀ᵐ x ∂μ, ∀ y ∈ L x, ∃ k : ℕ, (⇑e.symm)^[k] y ∈ J.atom ((⇑e.symm)^[k] x)) :
    ∀ᵐ x ∂μ, ∀ y ∈ L x, ∃ n : ℕ,
      (⇑e.symm)^[n] x ∈ U ∧ (⇑e.symm)^[n] y ∈ U ∧
        idx ((⇑e.symm)^[n] x) = idx ((⇑e.symm)^[n] y) := by
  have hAll : ∀ᵐ x ∂μ, ∀ k : ℕ, ∃ j : ℕ, (⇑e.symm)^[j] ((⇑e.symm)^[k] x) ∈ U :=
    ae_all_iff.mpr fun k => ((he.symm e).iterate k).quasiMeasurePreserving.ae hVisit
  filter_upwards [hExhaust, hAll] with x hx hPast
  intro y hy
  obtain ⟨k, hk⟩ := hx y hy
  obtain ⟨j, hj⟩ := hPast k
  have h := (P.mem_backwardJoin_atom_iff e _ _).mp hk j
  refine ⟨j + k, ?_⟩
  simp only [Function.iterate_add_apply]
  exact ⟨hj, hSeed _ hj _ h⟩

/-- The orbit saturation of a set under an invertible measurable map. -/
def orbitHull (e : X ≃ᵐ X) (S : Set X) : Set X :=
  {x | ∃ n : ℕ, (⇑e)^[n] x ∈ S ∨ (⇑e.symm)^[n] x ∈ S}

theorem subset_orbitHull (e : X ≃ᵐ X) (S : Set X) : S ⊆ orbitHull e S :=
  fun _ hx => ⟨0, Or.inl hx⟩

theorem measurableSet_orbitHull (e : X ≃ᵐ X) {S : Set X} (hS : MeasurableSet S) :
    MeasurableSet (orbitHull e S) := by
  rw [show orbitHull e S = ⋃ n : ℕ, (⇑e)^[n] ⁻¹' S ∪ (⇑e.symm)^[n] ⁻¹' S by
    ext x; simp [orbitHull]]
  exact MeasurableSet.iUnion fun n =>
    ((e.measurable.iterate n) hS).union ((e.symm.measurable.iterate n) hS)

theorem mem_orbitHull_apply_iff (e : X ≃ᵐ X) (S : Set X) (x : X) :
    e x ∈ orbitHull e S ↔ x ∈ orbitHull e S := by
  constructor
  · rintro ⟨n, hn | hn⟩
    · exact ⟨n + 1, Or.inl hn⟩
    · cases n with
      | zero => exact ⟨1, Or.inl hn⟩
      | succ n =>
        exact ⟨n, Or.inr (by
          rwa [Function.iterate_succ_apply (f := ⇑e.symm), e.symm_apply_apply] at hn)⟩
  · rintro ⟨n, hn | hn⟩
    · cases n with
      | zero => exact ⟨1, Or.inr (by simpa only [Function.iterate_zero, Function.iterate_one,
          id_eq, e.symm_apply_apply] using hn)⟩
      | succ n => exact ⟨n, Or.inl hn⟩
    · exact ⟨n + 1, Or.inr (by rwa [Function.iterate_succ_apply (f := ⇑e.symm), e.symm_apply_apply])⟩

theorem measure_orbitHull_eq_zero {μ : Measure X} (e : X ≃ᵐ X)
    (he : MeasurePreserving e μ μ) {S : Set X} (hS : MeasurableSet S) (hNull : μ S = 0) :
    μ (orbitHull e S) = 0 := by
  rw [show orbitHull e S = ⋃ n : ℕ, (⇑e)^[n] ⁻¹' S ∪ (⇑e.symm)^[n] ⁻¹' S by
    ext x; simp [orbitHull]]
  exact measure_iUnion_null fun n => measure_union_null
    (((he.iterate n).measure_preimage hS.nullMeasurableSet).trans hNull)
    ((((he.symm e).iterate n).measure_preimage hS.nullMeasurableSet).trans hNull)

/-- A typical base point can meet every point on its leaf in a common seed
plaque in the past. There is a conull invariant Borel union of whole leaves
covered by iterates of the seed. The retained seed labels are measurable. -/
theorem exists_invariant_leafHull
    [StandardBorelSpace A]
    (e : X ≃ᵐ X) (μ : Measure X) (he : MeasurePreserving e μ μ)
    {U : Set X} (hU : MeasurableSet U)
    (idx : X → A) (hIdx : Measurable idx) (ν : Measure A)
    (κ : Kernel A X) [IsMarkovKernel κ] (hDis : μ.restrict U = κ ∘ₘ ν)
    (hSupp : ∀ᵐ a ∂ν, ∀ᵐ x ∂κ a, x ∈ U ∧ idx x = a)
    (L : X → Set X) (hRefl : ∀ x, x ∈ L x)
    (hSame : ∀ x ∈ U, ∀ y ∈ U, idx x = idx y → L x = L y)
    (hEquiv : ∀ x y, e y ∈ L (e x) ↔ y ∈ L x)
    (hVisit : ∀ᵐ x ∂μ, ∀ y ∈ L x, ∃ n : ℕ,
      (⇑e.symm)^[n] x ∈ U ∧ (⇑e.symm)^[n] y ∈ U ∧
        idx ((⇑e.symm)^[n] x) = idx ((⇑e.symm)^[n] y)) :
    ∃ A₀ : Set A, MeasurableSet A₀ ∧
      let Z := orbitHull e (U ∩ idx ⁻¹' A₀)
      MeasurableSet Z ∧ μ Zᶜ = 0 ∧ (∀ x, e x ∈ Z ↔ x ∈ Z) ∧
      ∀ x ∈ Z, L x ⊆ Z := by
  classical
  obtain ⟨N, hNsub, hN, hNnull⟩ := exists_measurable_superset_of_null (ae_iff.mp hVisit)
  let supported := {a | ∀ᵐ x ∂κ a, x ∈ U ∧ idx x = a}
  have hSupported : MeasurableSet supported := by
    have hGraph : MeasurableSet {p : A × X | p.2 ∈ U ∧ idx p.2 = p.1} :=
      (measurable_snd hU).inter (measurableSet_eq_fun (hIdx.comp measurable_snd) measurable_fst)
    change MeasurableSet {a | ∀ᵐ x ∂κ a, x ∈ U ∧ idx x = a}
    simp_rw [ae_iff]
    exact measurableSet_eq_fun (Kernel.measurable_kernel_prodMk_left (κ := κ) hGraph.compl)
      measurable_const
  let good (G : Set X) := supported ∩ {a | κ a G = 1}
  have hGood (G : Set X) (hG : MeasurableSet G) : MeasurableSet (good G) :=
    hSupported.inter ((κ.measurable_coe hG) (measurableSet_singleton 1))
  let bad (G : Set X) := U ∩ idx ⁻¹' (good G)ᶜ
  have hBad (G : Set X) (hG : MeasurableSet G) : MeasurableSet (bad G) :=
    hU.inter (hIdx (hGood G hG).compl)
  have hBadNull (G : Set X) (hG : MeasurableSet G) (hGnull : μ Gᶜ = 0) : μ (bad G) = 0 := by
    have hAE : ∀ᵐ x ∂μ.restrict U, x ∈ G :=
      Measure.restrict_le_self.absolutelyContinuous.ae_le (ae_iff.mpr hGnull)
    rw [hDis] at hAE
    have hA : ∀ᵐ a ∂ν, ∀ᵐ x ∂κ a, x ∈ G := Measure.ae_ae_of_ae_bind κ.aemeasurable hAE
    have hNull : ∀ᵐ a ∂ν, κ a (bad G) = 0 := by
      filter_upwards [hA, hSupp] with a ha hs
      have hMass : κ a G = 1 := by
        simpa only [Measure.restrict_apply_univ, measure_univ] using
          congrArg (fun m : Measure X => m univ) (Measure.restrict_eq_self_of_ae_mem ha)
      have hAvoid : ∀ᵐ x ∂κ a, x ∉ bad G := by
        filter_upwards [hs] with x hx
        exact fun hb => hb.2 ⟨hx.2.symm ▸ hs, hx.2.symm ▸ hMass⟩
      rw [ae_iff] at hAvoid
      rwa [show {x | ¬x ∉ bad G} = bad G by ext x; simp] at hAvoid
    have hVal := congrArg (fun m : Measure X => m (bad G)) hDis
    rw [Measure.restrict_apply (hBad G hG), inter_eq_left.mpr inter_subset_left,
      Measure.bind_apply (hBad G hG) κ.aemeasurable, lintegral_congr_ae hNull, lintegral_zero] at hVal
    exact hVal
  let G : ℕ → Set X := Nat.rec Nᶜ (fun _ g => g ∩ (orbitHull e (bad g))ᶜ)
  have hG (n : ℕ) : MeasurableSet (G n) := by
    induction n with
    | zero => exact hN.compl
    | succ n ih => exact ih.inter (measurableSet_orbitHull e (hBad _ ih)).compl
  have hGnull (n : ℕ) : μ (G n)ᶜ = 0 := by
    induction n with
    | zero =>
      change μ Nᶜᶜ = 0
      rwa [compl_compl]
    | succ n ih =>
      change μ (G n ∩ (orbitHull e (bad (G n)))ᶜ)ᶜ = 0
      rw [compl_inter, compl_compl]
      exact measure_union_null ih (measure_orbitHull_eq_zero e he (hBad _ (hG n))
        (hBadNull _ (hG n) ih))
  let A₀ := ⋂ n : ℕ, good (G n)
  let S := U ∩ idx ⁻¹' A₀
  let Z := orbitHull e S
  have hA₀ : MeasurableSet A₀ := MeasurableSet.iInter fun n => hGood (G n) (hG n)
  have hGAll : ∀ᵐ x ∂μ, ∀ n, x ∈ G n :=
    ae_all_iff.mpr fun n => ae_iff.mpr (hGnull n)
  have hChoose (a : A) (ha : a ∈ A₀) : ∃ x, x ∈ U ∧ idx x = a ∧ ∀ n, x ∈ G n := by
    have hMem : ∀ᵐ x ∂κ a, ∀ n, x ∈ G n := by
      apply ae_all_iff.mpr
      intro n
      have hMass : κ a (G n) = 1 := ((mem_iInter.mp ha) n).2
      exact (ae_mem_iff_measure_eq (hG n).nullMeasurableSet).mpr
        (hMass.trans (measure_univ : κ a univ = 1).symm)
    have hs : ∀ᵐ x ∂κ a, x ∈ U ∧ idx x = a := ((mem_iInter.mp ha) 0).1
    obtain ⟨x, hx, hAll⟩ := (hs.and hMem).exists
    exact ⟨x, hx.1, hx.2, hAll⟩
  have hHit (x : X) (hx : ∀ n, x ∈ G n) (j : ℕ)
      (h : (⇑e.symm)^[j] x ∈ U) : (⇑e.symm)^[j] x ∈ S := by
    refine ⟨h, mem_iInter.mpr fun n => ?_⟩
    by_contra hn
    exact (hx (n + 1)).2 ⟨j, Or.inr ⟨h, hn⟩⟩
  have hSub (x : X) (hx : ∀ n, x ∈ G n) : L x ⊆ Z := by
    intro y hy
    have hGood : ∀ y ∈ L x, ∃ n : ℕ,
        (⇑e.symm)^[n] x ∈ U ∧ (⇑e.symm)^[n] y ∈ U ∧
          idx ((⇑e.symm)^[n] x) = idx ((⇑e.symm)^[n] y) := by
      by_contra hn
      exact hx 0 (hNsub hn)
    obtain ⟨n, hxn, hyn, heq⟩ := hGood y hy
    have hLabel : idx ((⇑e.symm)^[n] x) ∈ A₀ := (hHit x hx n hxn).2
    have hLabel' : idx ((⇑e.symm)^[n] y) ∈ A₀ := by rwa [← heq]
    exact ⟨n, Or.inr ⟨hyn, hLabel'⟩⟩
  have hSsat (x : X) (hx : x ∈ S) : L x ⊆ Z := by
    obtain ⟨y, hy, hIdx, hAll⟩ := hChoose (idx x) hx.2
    rw [hSame x hx.1 y hy hIdx.symm]
    exact hSub y hAll
  have hInv (x : X) : e x ∈ Z ↔ x ∈ Z := mem_orbitHull_apply_iff e S x
  have hInv' (x : X) : e.symm x ∈ Z ↔ x ∈ Z := by simpa using (hInv (e.symm x)).symm
  have hIter (n : ℕ) (x : X) : (⇑e)^[n] x ∈ Z ↔ x ∈ Z := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', hInv, ih]
  have hIter' (n : ℕ) (x : X) : (⇑e.symm)^[n] x ∈ Z ↔ x ∈ Z := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', hInv', ih]
  have hEquiv' (x y : X) : e.symm y ∈ L (e.symm x) ↔ y ∈ L x := by
    simpa using (hEquiv (e.symm x) (e.symm y)).symm
  have hL (n : ℕ) (x y : X) (hy : y ∈ L x) : (⇑e)^[n] y ∈ L ((⇑e)^[n] x) := by
    induction n with
    | zero => exact hy
    | succ n ih => simpa only [Function.iterate_succ_apply'] using (hEquiv _ _).mpr ih
  have hL' (n : ℕ) (x y : X) (hy : y ∈ L x) : (⇑e.symm)^[n] y ∈ L ((⇑e.symm)^[n] x) := by
    induction n with
    | zero => exact hy
    | succ n ih => simpa only [Function.iterate_succ_apply'] using (hEquiv' _ _).mpr ih
  refine ⟨A₀, hA₀, measurableSet_orbitHull e (hU.inter (hIdx hA₀)),
    ae_iff.mp (hGAll.mono fun x hx => hSub x hx (hRefl x)), hInv, ?_⟩
  rintro x ⟨n, hx | hx⟩ y hy
  · exact (hIter n y).mp (hSsat _ hx (hL n x y hy))
  · exact (hIter' n y).mp (hSsat _ hx (hL' n x y hy))

end RenormalisationCLT.Pesin.Maldonado.SRBDensityAux

namespace RenormalisationCLT.Pesin

variable {M : Type*} [MetricSpace M] {T : M ≃ₜ M}

/-- A time step maps each global unstable set onto the corresponding
global unstable set at the next point. -/
theorem apply_mem_globalUnstable_iff {x y : M} :
    T y ∈ globalUnstable T (T x) ↔ y ∈ globalUnstable T x := by
  constructor
  · rintro ⟨c, hc, h⟩
    obtain ⟨N, hN⟩ := eventually_atTop.mp h
    refine ⟨c, hc, eventually_atTop.mpr ⟨N, fun n hn => ?_⟩⟩
    have h := hN (n + 1) (hn.trans (Nat.le_succ n))
    change dist ((⇑T.symm)^[n + 1] (T x)) ((⇑T.symm)^[n + 1] (T y)) ≤ _ at h
    simp only [Function.iterate_succ_apply, T.symm_apply_apply] at h
    apply h.trans (Real.exp_le_exp.mpr ?_)
    exact mul_le_mul_of_nonpos_left (by exact_mod_cast Nat.le_succ n) (neg_nonpos.mpr hc.le)
  · rintro ⟨c, hc, h⟩
    obtain ⟨N, hN⟩ := eventually_atTop.mp h
    refine ⟨c / 2, half_pos hc, eventually_atTop.mpr ⟨max (N + 1) 2, fun n hn => ?_⟩⟩
    have hn' : 1 ≤ n := (by decide : 1 ≤ 2).trans ((le_max_right _ _).trans hn)
    have h := hN (n - 1) (Nat.le_sub_of_add_le ((le_max_left _ _).trans hn))
    have hStep (z : M) : (⇑T.symm)^[n] (T z) = (⇑T.symm)^[n - 1] z := by
      conv_lhs => rw [← Nat.sub_add_cancel hn']
      rw [Function.iterate_succ_apply, T.symm_apply_apply]
    change dist ((⇑T.symm)^[n] (T x)) ((⇑T.symm)^[n] (T y)) ≤ _
    rw [hStep, hStep]
    refine h.trans (Real.exp_le_exp.mpr ?_)
    rw [Nat.cast_sub hn', Nat.cast_one]
    have htwo : (2 : ℝ) ≤ n := by exact_mod_cast (le_max_right (N + 1) 2).trans hn
    nlinarith [mul_nonneg hc.le (sub_nonneg.mpr htwo)]

end RenormalisationCLT.Pesin
