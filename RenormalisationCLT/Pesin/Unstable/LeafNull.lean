import RenormalisationCLT.Pesin.Defs.Unstable
import Mathlib.Dynamics.Ergodic.Conservative
import Mathlib.MeasureTheory.Measure.Prod

open Set Filter Topology MeasureTheory

namespace RenormalisationCLT.Pesin

variable {M : Type*} [MetricSpace M] [SecondCountableTopology M]
  [MeasurableSpace M] [BorelSpace M]

/-- A global unstable leaf has zero mass for every non-atomic finite invariant
measure. Recurrence for the inverse map on the product excludes distinct
asymptotic pairs on a set of full product measure. -/
theorem measure_globalUnstable_eq_zero (T : M ≃ₜ M) (μ : Measure M) [IsFiniteMeasure μ]
    (hT : MeasurePreserving T μ μ) (hμ : ∀ x, μ {x} = 0) (x : M) :
    μ (globalUnstable T x) = 0 := by
  have hInv : MeasurePreserving T.symm μ μ := hT.symm T.toMeasurableEquiv
  let S := Prod.map T.symm T.symm
  have hS : MeasurePreserving S (μ.prod μ) (μ.prod μ) := hInv.prod hInv
  have hIter (n : ℕ) (p : M × M) :
      S^[n] p = (T.symm^[n] p.1, T.symm^[n] p.2) := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [Function.iterate_succ_apply', ih, S, Prod.map_apply]
  have hRec := hS.conservative.ae_frequently_mem_of_mem_nhds
  have hAvoid : ∀ᵐ p ∂(μ.prod μ), p.2 ∈ globalUnstable T p.1 → p.1 = p.2 := by
    filter_upwards [hRec] with p hp hLeaf
    by_contra hne
    have hr : 0 < dist p.1 p.2 / 2 := half_pos (dist_pos.mpr hne)
    let V : Set (M × M) := {q | dist p.1 p.2 / 2 < dist q.1 q.2}
    have hV : V ∈ 𝓝 p :=
      (isOpen_lt continuous_const (continuous_fst.dist continuous_snd)).mem_nhds (by
        change dist p.1 p.2 / 2 < dist p.1 p.2
        linarith)
    obtain ⟨c, hc, hdist⟩ := hLeaf
    have hExp : Tendsto (fun n : ℕ => Real.exp (-c * n)) atTop (𝓝 0) := by
      have hEq : (fun n : ℕ => Real.exp (-c * n)) =
          (fun v : ℝ => Real.exp (-v)) ∘ (fun n : ℕ => c * (n : ℝ)) := by
        funext n
        simp only [Function.comp_apply, neg_mul]
      rw [hEq]
      exact Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_natCast_atTop_atTop.const_mul_atTop hc)
    have hSmall : ∀ᶠ n : ℕ in atTop, dist (T.symm^[n] p.1) (T.symm^[n] p.2) < dist p.1 p.2 / 2 :=
      (hdist.and (hExp.eventually_lt_const hr)).mono fun _ hn => hn.1.trans_lt hn.2
    obtain ⟨n, hnV, hnSmall⟩ := ((hp V hV).and_eventually hSmall).exists
    rw [hIter] at hnV
    exact (not_lt_of_ge hnSmall.le) hnV
  let diag : Set (M × M) := {p | p.1 = p.2}
  have hDiagM : MeasurableSet diag := measurableSet_eq_fun measurable_fst measurable_snd
  have hDiag : (μ.prod μ) diag = 0 := by
    rw [Measure.prod_apply hDiagM]
    have hSection (y : M) : Prod.mk y ⁻¹' diag = {y} := by
      ext z
      simp [diag, eq_comm]
    simp only [hSection, hμ, lintegral_zero]
  have hDiagAE : ∀ᵐ p ∂(μ.prod μ), p ∉ diag := ae_iff.mpr (by simpa using hDiag)
  have hPair : (μ.prod μ) (globalUnstable T x ×ˢ globalUnstable T x) = 0 := by
    have hAE : ∀ᵐ p ∂(μ.prod μ), p ∉ globalUnstable T x ×ˢ globalUnstable T x := by
      filter_upwards [hAvoid, hDiagAE] with p hp hd hmem
      exact hd (hp (mem_globalUnstable_trans (mem_globalUnstable_symm hmem.1) hmem.2))
    have hNull := ae_iff.mp hAE
    change (μ.prod μ) {p | ¬ p ∉ globalUnstable T x ×ˢ globalUnstable T x} = 0 at hNull
    have hSet : {p | ¬ p ∉ globalUnstable T x ×ˢ globalUnstable T x} =
        globalUnstable T x ×ˢ globalUnstable T x := by
      ext p
      exact not_not
    rwa [hSet] at hNull
  rw [Measure.prod_prod] at hPair
  exact (mul_eq_zero.mp hPair).elim id id

end RenormalisationCLT.Pesin
