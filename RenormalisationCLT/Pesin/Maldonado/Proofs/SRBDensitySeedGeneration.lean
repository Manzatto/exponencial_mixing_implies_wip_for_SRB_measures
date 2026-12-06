import RenormalisationCLT.Pesin.Maldonado.Proofs.SRBDensityPlaqueContraction
import RenormalisationCLT.Pesin.Maldonado.Proofs.SRBDensityPartition
import Mathlib.Dynamics.Ergodic.Conservative
import Mathlib.Dynamics.Ergodic.Ergodic

/-! Shrinking pullbacks of seed atoms along returns to a Pesin block. -/

open Filter Function MeasureTheory Metric Set
open scoped Topology

namespace RenormalisationCLT.Pesin.Maldonado

variable {M : Type*} [MeasurableSpace M] {μ : Measure M} [IsFiniteMeasure μ]

/-- Almost every orbit of an ergodic finite measure visits a measurable
set of positive measure at arbitrarily late times. -/
theorem ae_frequently_iterate_mem_of_ergodic {T : M → M} (herg : Ergodic T μ)
    {S : Set M} (hS : MeasurableSet S) (hμS : μ S ≠ 0) :
    ∀ᵐ x ∂μ, ∃ᶠ n in atTop, T^[n] x ∈ S := by
  let V (n : ℕ) := (T^[n]) ⁻¹' S
  let D := ⋂ k : ℕ, ⋃ n : Set.Ici k, V n.val
  have hD : MeasurableSet D := MeasurableSet.iInter fun k =>
    MeasurableSet.iUnion fun n : Set.Ici k => (herg.toMeasurePreserving.measurable.iterate n.val) hS
  have hMem (x : M) : x ∈ D ↔ ∀ k : ℕ, ∃ n ≥ k, T^[n] x ∈ S := by
    simp only [D, mem_iInter, mem_iUnion]
    constructor
    · intro hx k
      obtain ⟨n, hn⟩ := hx k
      exact ⟨n.val, n.property, hn⟩
    · intro hx k
      obtain ⟨n, hn, hV⟩ := hx k
      exact ⟨⟨n, hn⟩, hV⟩
  have hInv : T ⁻¹' D = D := by
    ext x
    rw [mem_preimage, hMem, hMem]
    constructor
    · intro hx k
      obtain ⟨n, hn, h⟩ := hx k
      exact ⟨n + 1, hn.trans (Nat.le_succ _), by simpa only [Function.iterate_succ_apply]⟩
    · intro hx k
      obtain ⟨n, hn, h⟩ := hx (k + 1)
      cases n with
      | zero => exact (Nat.not_succ_le_zero _ hn).elim
      | succ n =>
        exact ⟨n, Nat.le_of_succ_le_succ hn, by simpa only [Function.iterate_succ_apply] using h⟩
  have hRec := herg.toMeasurePreserving.conservative.ae_mem_imp_frequently_image_mem
    hS.nullMeasurableSet
  have hFull : ∀ᵐ x ∂μ, x ∈ D := by
    rcases herg.toPreErgodic.ae_mem_or_ae_notMem hD.nullMeasurableSet
      (by rw [hInv]) with hFull | hEmpty
    · exact hFull
    · have hNull : ∀ᵐ x ∂μ, x ∉ S := by
        filter_upwards [hEmpty, hRec] with x hx hy hxs
        exact hx ((hMem x).mpr (frequently_atTop.mp (hy hxs)))
      exact (hμS (measure_eq_zero_iff_ae_notMem.mpr hNull)).elim
  exact hFull.mono fun x hx => frequently_atTop.mpr ((hMem x).mp hx)

variable [MetricSpace M] [BorelSpace M]
  {T : M ≃ₜ M} {du ds : ℕ} {lam δ κ τ D : ℝ}

omit [BorelSpace M] in
/-- Pullbacks of seed atoms shrink along returns to a positive-measure
collection of uniformly bounded plaques in one Pesin block. -/
theorem ae_pullback_seed_atoms_shrink_of_ergodic
    (C : LyapunovCharts T μ lam δ du ds) (herg : Ergodic T μ)
    (P : Pesin.MeasurablePartition M)
    {S : Set M} (hS : MeasurableSet S) (hμS : μ S ≠ 0) (hτ : 0 < τ) (hκ : 0 < κ)
    (hAtoms : ∀ x ∈ S, ∃ z ∈ C.pesinSet τ, P.atom x ⊆ C.localUnstable z (C.rad z) ∧
      ∀ y ∈ P.atom x, dist y x ≤ D)
    (hPair : ∀ z ∈ C.reg, ∀ u ∈ C.localUnstable z (C.rad z),
      ∀ v ∈ C.localUnstable z (C.rad z), ∀ n : ℕ,
        dist ((⇑T.symm)^[n] u) ((⇑T.symm)^[n] v) ≤
          (C.rad z)⁻¹ ^ 2 * Real.exp (-κ * n) * dist u v) :
    ∀ᵐ x ∂μ, ∀ ε > 0, ∃ n : ℕ,
      ((⇑T)^[n]) ⁻¹' P.atom ((⇑T)^[n] x) ⊆ ball x ε := by
  filter_upwards [ae_frequently_iterate_mem_of_ergodic herg hS hμS] with x hx
  intro ε hε
  have hExp : Tendsto (fun n : ℕ => Real.exp (-κ * n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, neg_mul] using Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop hκ)
  have hSmall : ∀ᶠ n : ℕ in atTop, τ⁻¹ ^ 2 * D * Real.exp (-κ * n) < ε := by
    have h := hExp.const_mul (τ⁻¹ ^ 2 * D)
    rw [mul_zero] at h
    exact h.eventually_lt_const hε
  obtain ⟨n, hnS, hnε⟩ := (hx.and_eventually hSmall).exists
  obtain ⟨z, hz, hPlaque, hDiam⟩ := hAtoms _ hnS
  have hτRad : (C.rad z)⁻¹ ^ 2 ≤ τ⁻¹ ^ 2 :=
    pow_le_pow_left₀ (inv_nonneg.mpr (C.rad_pos _ hz.1).le) (inv_anti₀ hτ hz.2) 2
  refine ⟨n, fun y hy => ?_⟩
  have h := hPair z hz.1 _ (hPlaque hy) _ (hPlaque (P.mem_atom_self _)) n
  have hLeft : LeftInverse (⇑T.symm) (⇑T) := T.symm_apply_apply
  rw [hLeft.iterate n y, hLeft.iterate n x] at h
  refine (h.trans ?_).trans_lt hnε
  rw [mul_right_comm ((C.rad z)⁻¹ ^ 2)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul hτRad (hDiam _ hy) dist_nonneg (sq_nonneg _)) (Real.exp_pos _).le

/-- If the seed fibers lie in unstable sets on a positive-mass region, then
almost every increasing atom lies in one global unstable set. -/
theorem ae_backwardJoin_atom_subset_globalUnstable_of_return
    (P : Pesin.MeasurablePartition M) (herg : Ergodic T μ)
    {S : Set M} (hS : MeasurableSet S) (hμS : μ S ≠ 0)
    (hAtoms : ∀ x ∈ S, P.atom x ⊆ globalUnstable T x) :
    ∀ᵐ x ∂μ, (P.backwardJoin T.toMeasurableEquiv).atom x ⊆ globalUnstable T x := by
  let e := T.toMeasurableEquiv
  have hInv : Ergodic T.symm μ :=
    (show Ergodic e μ from herg).symm
  filter_upwards [ae_frequently_iterate_mem_of_ergodic hInv hS hμS] with x hx
  obtain ⟨k, hk⟩ := hx.exists
  intro y hy
  have hAtom : (⇑T.symm)^[k] y ∈ P.atom ((⇑T.symm)^[k] x) :=
    (P.mem_backwardJoin_atom_iff e x y).mp hy k
  have h := hAtoms _ hk hAtom
  obtain ⟨c, hc, h⟩ := h
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  refine ⟨c / 2, half_pos hc, eventually_atTop.mpr ⟨max (N + k) (2 * k), ?_⟩⟩
  intro n hn
  have hkn : k ≤ n := by omega
  have hnN : N ≤ n - k := by omega
  have hShift := hN (n - k) hnN
  simp only [← Function.iterate_add_apply, Nat.sub_add_cancel hkn] at hShift
  refine hShift.trans (Real.exp_le_exp.mpr ?_)
  rw [Nat.cast_sub hkn]
  have hn₂ : (2 * k : ℕ) ≤ n := le_trans (le_max_right _ _) hn
  have hn₂' : 2 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn₂
  nlinarith only [mul_le_mul_of_nonneg_left hn₂' hc.le]

end RenormalisationCLT.Pesin.Maldonado
