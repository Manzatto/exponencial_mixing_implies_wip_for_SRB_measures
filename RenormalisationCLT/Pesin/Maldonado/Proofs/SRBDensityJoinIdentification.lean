import RenormalisationCLT.Pesin.Maldonado.Proofs.SRBDensityReferenceTrajectory
import RenormalisationCLT.Pesin.Maldonado.Proofs.SRBDensityPartition

/-! Identify the reference measure on the increasing join of a seed partition. -/

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory

noncomputable section

namespace RenormalisationCLT.Pesin.MeasurablePartition

open RenormalisationCLT.Pesin.Maldonado.SRBDensityAux

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
  [StandardBorelSpace X] [Nonempty X]

attribute [local irreducible] backwardJacWeight

set_option maxHeartbeats 5000000 in
/-- One-step change of variables on the join atoms, absolute continuity, and
shrinking forward refinements identify the increasing partition conditionals. -/
theorem ae_condMeasure_eq_normalizeReference_of_backwardJoin
    (P : MeasurablePartition X) (e : X ≃ᵐ X) (μ : Measure X) [IsFiniteMeasure μ]
    (hμ : MeasurePreserving e μ μ) (vol : Measure X)
    {φ : X → ℝ} (hφ : Measurable φ) (K : Kernel (ℕ → Bool) X) [IsSFiniteKernel K]
    {base : (ℕ → Bool) → X} (hb : Measurable base) (x₀ : X)
    (hShrink : let J := P.backwardJoin e
      ∀ᵐ x ∂μ, ∀ ε > 0, ∃ n : ℕ, ((⇑e)^[n]) ⁻¹' J.atom ((⇑e)^[n] x) ⊆ Metric.ball x ε)
    (hKernel : let J := P.backwardJoin e
      ∀ᵐ x ∂μ, K (J.index x) = vol.restrict (J.atom x))
    (hAC : ∀ᵐ x ∂μ, (P.backwardJoin e).condMeasure μ x ≪ vol)
    (hMass : ∀ᵐ x ∂μ, vol ((P.backwardJoin e).atom x) ≠ 0 ∧
      vol ((P.backwardJoin e).atom x) ≠ ∞)
    (hBound : let J := P.backwardJoin e
      ∀ᵐ x ∂μ, ∃ B : ℝ≥0∞, B ≠ ∞ ∧ ∀ y ∈ J.atom x,
        backwardJacWeight e.symm φ (base (J.index x)) y ≤ B)
    (hSum : let J := P.backwardJoin e
      ∀ᵐ x ∂μ, Summable (backwardLogJacTerm e.symm φ (base (J.index x)) x) ∧
        ∀ y ∈ J.atom x, Summable (backwardLogJacTerm e.symm φ x y))
    (hPos : ∀ n : ℕ, ∀ᵐ x ∂μ, let J := P.backwardJoin e
      (vol.restrict (J.atom x)) ((J.pullback (e.measurable.iterate n)).atom x) ≠ 0)
    (hJac : let J := P.backwardJoin e
      ∀ᵐ x ∂μ, ((vol.restrict (J.atom x)).withDensity
        (fun y => ENNReal.ofReal (Real.exp (φ y)))).map e = vol.restrict (e '' J.atom x)) :
    let J := P.backwardJoin e
    ∀ᵐ x ∂μ, J.condMeasure μ x =
      normalizeReference ((vol.restrict (J.atom x)).withDensity (backwardJacWeight e.symm φ x)) := by
  let J := P.backwardJoin e
  have hMeas (x : X) : MeasurableSet (J.atom x) :=
    measurableSet_eq_fun J.measurable_index measurable_const
  have hMono := P.backwardJoin_comap_mono e
  have hShrink' : ∀ᵐ x ∂μ, ∀ ε > 0, ∃ n : ℕ,
      (J.pullback (e.measurable.iterate n)).atom x ⊆ Metric.ball x ε := hShrink
  have hJacMeas : Measurable (uncurry (fun a => backwardJacWeight e.symm φ (base a))) :=
    (measurable_uncurry_backwardJacWeight e.symm.measurable hφ).comp
      ((hb.comp measurable_fst).prodMk measurable_snd)
  let KW := K.withDensity (fun a => backwardJacWeight e.symm φ (base a))
  have hKW (a : ℕ → Bool) : KW a = (K a).withDensity (backwardJacWeight e.symm φ (base a)) :=
    Kernel.withDensity_apply _ hJacMeas a
  have hK : ∀ᵐ a ∂μ.map J.index, KW a univ ≠ 0 ∧ KW a univ ≠ ∞ ∧
      ∀ᵐ y ∂K a, J.index y = a := by
    have hGraph : MeasurableSet {z : (ℕ → Bool) × X | J.index z.2 = z.1} :=
      measurableSet_eq_fun (J.measurable_index.comp measurable_snd) measurable_fst
    have hMassMeas := KW.measurable_coe MeasurableSet.univ
    have hFiberMeas : MeasurableSet {a | ∀ᵐ y ∂K a, J.index y = a} := by
      simp_rw [ae_iff]
      exact measurableSet_eq_fun (Kernel.measurable_kernel_prodMk_left (κ := K) hGraph.compl)
        measurable_const
    have hGoodMeas : MeasurableSet {a | KW a univ ≠ 0 ∧ KW a univ ≠ ∞ ∧
        ∀ᵐ y ∂K a, J.index y = a} :=
      ((hMassMeas (measurableSet_singleton 0)).compl.inter
        ((hMassMeas (measurableSet_singleton ∞)).compl.inter hFiberMeas))
    rw [ae_map_iff J.measurable_index.aemeasurable hGoodMeas]
    filter_upwards [hKernel, hMass, hBound] with x hx hMx hBx
    obtain ⟨B, hB, hBoundx⟩ := hBx
    have hSupp : ∀ᵐ y ∂K (J.index x), y ∈ J.atom x := by
      rw [hx]
      exact ae_restrict_mem (hMeas x)
    have hMassx : K (J.index x) univ ≠ 0 ∧ K (J.index x) univ ≠ ∞ := by
      rw [hx, Measure.restrict_apply_univ]
      exact hMx
    obtain ⟨h₁, h₂⟩ := withDensity_backwardJacWeight_mass e.symm.measurable hφ
      (base (J.index x)) (K (J.index x)) hMassx.1 hMassx.2 hB
      (hSupp.mono fun y hy => hBoundx y hy)
    rw [hKW]
    exact ⟨h₁, h₂, hSupp⟩
  have hAC' : ∀ᵐ x ∂μ, J.condMeasure μ x ≪ K (J.index x) := by
    filter_upwards [hKernel, hAC, J.ae_condMeasure_mem_atom μ] with x hx hAbs hSupp
    rw [hx, ← Measure.restrict_eq_self_of_ae_mem hSupp]
    exact hAbs.restrict _
  have hSum' : ∀ᵐ x ∂μ, Summable (backwardLogJacTerm e.symm φ (base (J.index x)) x) ∧
      ∀ᵐ y ∂K (J.index x), Summable (backwardLogJacTerm e.symm φ x y) := by
    filter_upwards [hKernel, hSum] with x hx hs
    rw [hx]
    exact ⟨hs.1, (ae_restrict_mem (hMeas x)).mono fun y hy => hs.2 y hy⟩
  have hPos' (n : ℕ) : ∀ᵐ x ∂μ,
      K (J.index x) ((J.pullback (e.measurable.iterate n)).atom x) ≠ 0 := by
    filter_upwards [hKernel, hPos n] with x hx hpx
    rwa [hx]
  have hEvery : ∀ᵐ x ∂μ, ∀ i : ℕ,
      K (J.index ((⇑e)^[i] x)) = vol.restrict (J.atom ((⇑e)^[i] x)) ∧
      ((vol.restrict (J.atom ((⇑e)^[i] x))).withDensity
        (fun y => ENNReal.ofReal (Real.exp (φ y)))).map e =
          vol.restrict (e '' J.atom ((⇑e)^[i] x)) ∧
      ∀ y ∈ J.atom ((⇑e)^[i] x), Summable (backwardLogJacTerm e.symm φ ((⇑e)^[i] x) y) :=
    ae_all_iff.mpr fun i => (hμ.iterate i).quasiMeasurePreserving.ae
      (hKernel.and (hJac.and (hSum.mono fun _ hx => hx.2)))
  have hTraj (n : ℕ) : ∀ᵐ x ∂μ, ∃ w : ℕ → Measure X,
      w 0 = (K (J.index x)).restrict ((J.pullback (e.measurable.iterate n)).atom x) ∧
      w n = K (J.index ((⇑e)^[n] x)) ∧
      (∀ i < n, ((w i).withDensity (fun y => ENNReal.ofReal (Real.exp (φ y)))).map e = w (i + 1)) ∧
      (∀ i < n, ∀ᵐ y ∂w i, Summable (backwardLogJacTerm e.symm φ ((⇑e)^[i] x) y)) := by
    filter_upwards [hKernel, hEvery] with x hx h
    rw [hx, (h n).1]
    exact J.exists_reference_trajectory_of_atom_jacobian e vol φ n x hMono
      (fun i _ => (h i).2.1)
      (fun i _ => (ae_restrict_mem (hMeas ((⇑e)^[i] x))).mono fun y hy => (h i).2.2 y hy)
  have hIdent := ae_condMeasure_eq_normalizeReference_of_ae_shrinking J e μ hμ hMono hShrink'
    hφ K hb x₀ (hK.mono fun a ha => by rwa [← hKW]) hAC' hSum' hPos' hTraj
  filter_upwards [hKernel, hIdent] with x hx hi
  rwa [hx] at hi

end RenormalisationCLT.Pesin.MeasurablePartition
