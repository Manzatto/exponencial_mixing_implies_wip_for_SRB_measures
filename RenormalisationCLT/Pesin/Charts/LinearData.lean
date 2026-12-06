import RenormalisationCLT.Pesin.Charts.FromOseledets
import RenormalisationCLT.Pesin.Charts.AdaptedFrame
import RenormalisationCLT.Pesin.Charts.RegularSet

/-! The linear data for Lyapunov charts on the regular set of an ergodic cocycle. -/

open Set MeasureTheory Filter Topology
open scoped ENNReal Matrix.Norms.L2Operator

noncomputable section

namespace RenormalisationCLT.PesinCharts

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {X : Type*} [MeasurableSpace X] {d : ℕ}

/-- Adapted frames on one invariant conull set. The one-step maps in these frames have
uniform bounds whenever the original cocycle and its inverse are uniformly bounded. -/
structure LyapunovLinearData (T : X ≃ᵐ X) (μ : Measure X)
    (A : X → Matrix (Fin d) (Fin d) ℝ) (lam ε : ℝ) (du ds : ℕ) where
  reg : Set X
  measurableSet_reg : MeasurableSet reg
  measure_reg_compl : μ regᶜ = 0
  apply_mem_reg_iff : ∀ x, T x ∈ reg ↔ x ∈ reg
  K : X → ℝ
  measurable_K : Measurable K
  one_le_K : ∀ x, 1 ≤ K x
  K_apply_le : ∀ x, K (T x) ≤ Real.exp ε * K x
  K_symm_apply_le : ∀ x, K (T.symm x) ≤ Real.exp ε * K x
  projection : X → Matrix (Fin d) (Fin d) ℝ
  measurable_projection : Measurable projection
  projection_idem : ∀ x ∈ reg, projection x * projection x = projection x
  projection_comm : ∀ x ∈ reg, A x * projection x = projection (T x) * A x
  lyapEstimates : ∀ x ∈ reg, LyapEstimates A projection T lam ε x (K x)
  finerLyapEstimates : ∀ x ∈ reg, LyapEstimates A projection T lam (ε / 2) x (K x)
  frame : reg → (Euc du × Euc ds) ≃L[ℝ] Euc d
  frame_eq_of_unstable : ∀ (x : reg) u, act (projection x) (frame x (u, 0)) = frame x (u, 0)
  frame_zero_of_cs : ∀ (x : reg) s, act (projection x) (frame x (0, s)) = 0
  frame_lyapNorm : ∀ (x : reg) z, lyapNorm A projection T (lam - ε) ε x (frame x z) =
    Real.sqrt (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)
  norm_frame_le : ∀ x, ‖(frame x : (Euc du × Euc ds) →L[ℝ] Euc d)‖ ≤ 2
  norm_frame_symm_le : ∀ x, ‖((frame x).symm : Euc d →L[ℝ] (Euc du × Euc ds))‖ ≤ K x
  step : reg → (Euc du × Euc ds) ≃L[ℝ] (Euc du × Euc ds)
  step_eq : ∀ (x : reg) z,
    frame ⟨T x, (apply_mem_reg_iff x).2 x.property⟩ (step x z) = act (A x) (frame x z)
  step_expand : ∀ (x : reg) (u : Euc du),
    (step x (u, 0)).2 = 0 ∧ Real.exp (lam - ε) * ‖u‖ ≤ ‖(step x (u, 0)).1‖
  step_contract : ∀ (x : reg) (s : Euc ds),
    (step x (0, s)).1 = 0 ∧ ‖(step x (0, s)).2‖ ≤ Real.exp ε * ‖s‖
  norm_step_le : ∀ x, ‖(step x : (Euc du × Euc ds) →L[ℝ] (Euc du × Euc ds))‖ ≤
    Real.sqrt 2 * Real.sqrt (‖A x‖ ^ 2 + Real.exp (2 * (lam - ε)) + Real.exp (2 * ε))
  norm_step_symm_le : ∀ x, ‖((step x).symm : (Euc du × Euc ds) →L[ℝ] (Euc du × Euc ds))‖ ≤
    Real.sqrt 2 * Real.sqrt (Real.exp (-(2 * (lam - ε))) + ‖(A x)⁻¹‖ ^ 2 + Real.exp (-(2 * ε)))

/-- Obtain a common unstable dimension and the adapted linear data on a measurable invariant
conull set. The spectral input states that `lam` is attained and bounds all positive limits
of forward logarithmic growth from below. -/
theorem exists_lyapunov_linearData {T : X ≃ᵐ X} {μ : Measure X} [IsProbabilityMeasure μ]
    (hT : Ergodic T μ) (A : X → Matrix (Fin d) (Fin d) ℝ) (hAm : Measurable A)
    (hA : ∀ x, (A x).det ≠ 0) (hint : ErgodicTheory.IntegrableLogNorm A μ)
    (hinv : ErgodicTheory.IntegrableLogNorm (fun x => (A x)⁻¹) μ) {lam : ℝ} (hlam : 0 < lam)
    (hspec : ∀ᵐ x ∂μ,
      (∃ v : Euc d, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * Real.log ‖act (fwdIt A T n x) v‖)
          atTop (𝓝 lam)) ∧
      ∀ (v : Euc d) (c : ℝ), 0 < c →
        Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * Real.log ‖act (fwdIt A T n x) v‖)
          atTop (𝓝 c) → lam ≤ c) :
    ∃ du ds : ℕ, 0 < du ∧ du + ds = d ∧ ∀ ε > 0,
      Nonempty (LyapunovLinearData T μ A lam ε du ds) := by
  classical
  obtain ⟨k, rates, E, _, _, h⟩ := lyapunov_pesin_of_oseledets hT A hA hAm hint hinv
  dsimp only at h
  obtain ⟨hPm, hrealized, hpositive, ⟨du, hdu, hdim⟩, hproj, hdata⟩ := h
  let J : Finset (Fin k) := Finset.univ.filter fun i => 0 < rates i
  let P : X → Matrix (Fin d) (Fin d) ℝ := fun x => obliqueProj (⨆ i ∈ J, E i x) (⨆ i ∈ Jᶜ, E i x)
  let U : X → Submodule ℝ (Euc d) := fun x => ⨆ i ∈ J, E i x
  obtain ⟨x₀, hpos₀, ⟨v₀, hv₀⟩, _⟩ := (hpositive.and hspec).exists
  have hJ : J.Nonempty := hpos₀ v₀ lam hlam hv₀
  have hduD : du ≤ d := by
    obtain ⟨x, hx⟩ := hdim.exists
    change Module.finrank ℝ (U x) = du at hx
    calc
      du = Module.finrank ℝ (U x) := hx.symm
      _ ≤ Module.finrank ℝ (Euc d) := Submodule.finrank_le _
      _ = d := finrank_euclideanSpace_fin
  have hRates : ∀ i, 0 < rates i → lam ≤ rates i := by
    obtain ⟨x, hreal, _, hmin⟩ := (hrealized.and hspec).exists
    intro i hi
    obtain ⟨v, _, _, hv⟩ := hreal i
    exact hmin v (rates i) hi hv
  let ds := d - du
  have hsum : du + ds = d := by omega
  refine ⟨du, ds, hdu hJ, hsum, fun ε hε => ?_⟩
  obtain ⟨K₁, hKm₁, hKone₁, hKT₁, hKS₁, hKgood₁⟩ := (hdata lam hRates ε hε).1
  obtain ⟨K₂, hKm₂, hKone₂, hKT₂, hKS₂, hKgood₂⟩ :=
    (hdata lam hRates (ε / 2) (by positivity)).1
  let K (x : X) := max (K₁ x) (K₂ x)
  have hKm : Measurable K := hKm₁.max hKm₂
  have hKone (x : X) : 1 ≤ K x := (hKone₁ x).trans (le_max_left _ _)
  have hExp : Real.exp (ε / 2) ≤ Real.exp ε := Real.exp_le_exp.mpr (by linarith)
  have hK₂ (x y : X) (h : K₂ y ≤ Real.exp (ε / 2) * K₂ x) :
      K₂ y ≤ Real.exp ε * K x := h.trans
    (mul_le_mul hExp (le_max_right _ _) (zero_le_one.trans (hKone₂ x)) (Real.exp_pos _).le)
  have hKT (x : X) : K (T x) ≤ Real.exp ε * K x :=
    max_le ((hKT₁ x).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (Real.exp_pos _).le))
      (hK₂ x _ (hKT₂ x))
  have hKS (x : X) : K (T.symm x) ≤ Real.exp ε * K x :=
    max_le ((hKS₁ x).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (Real.exp_pos _).le))
      (hK₂ x _ (hKS₂ x))
  let a := lam - ε
  have hreg : ∀ᵐ x ∂μ, (P x * P x = P x ∧ A x * P x = P (T x) * A x ∧
      (∀ v, act (P x) v = v ↔ v ∈ U x)) ∧ Module.finrank ℝ (U x) = du ∧
      LyapEstimates A P T lam ε x (K x) := by
    filter_upwards [hproj, hdim, hKgood₁] with x hp hd hk
    exact ⟨⟨hp.1, hp.2.1, fun v => (hp.2.2 v).1⟩, hd, hk.mono (le_max_left _ _)⟩
  have hFine : ∀ᵐ x ∂μ, LyapEstimates A P T lam (ε / 2) x (K x) := by
    filter_upwards [hKgood₂] with x hx
    exact hx.mono (le_max_right _ _)
  obtain ⟨R, hRm, hμR, hTR, hAll⟩ := exists_invariant_conull_subset hT.toMeasurePreserving
    (hreg.and hFine)
  have hR x hx := (hAll x hx).1
  have hframes (x : R) : ∃ Q : (Euc du × Euc ds) ≃L[ℝ] Euc d,
      (∀ u : Euc du, act (P x) (Q (u, 0)) = Q (u, 0)) ∧
      (∀ s : Euc ds, act (P x) (Q (0, s)) = 0) ∧
      ∀ z, lyapNorm A P T a ε x (Q z) = Real.sqrt (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) := by
    obtain ⟨⟨hP, hComm, hU⟩, hRank, hEst⟩ := hR x x.property
    have hRange : (Matrix.toEuclideanCLM (𝕜 := ℝ) (P x)).toLinearMap.range = U x := by
      ext v
      change (∃ w, act (P x) w = v) ↔ v ∈ U x
      constructor
      · rintro ⟨w, rfl⟩
        apply (hU _).mp
        rw [← act_mul, hP]
      · intro hv
        exact ⟨v, (hU v).mpr hv⟩
    obtain ⟨du', ds', Q, hdu', hsum', hU', hS', hQ⟩ :=
      exists_adapted_frame (a := a) (b := ε) hP hEst.1
    have hduEq : du' = du := hdu'.trans (hRange ▸ hRank)
    have hdsEq : ds' = ds := by omega
    clear hdu' hsum'
    subst du' ds'
    exact ⟨Q, hU', hS', hQ⟩
  choose Q hU hS hQ using hframes
  have hnorm (x : R) := norm_adapted_frame_le (Q x) (hQ x)
    (hR x x.property).2.2.2.1 (hR x x.property).2.2.2.2.1 (zero_le_one.trans (hKone x))
  let next : R → R := fun x => ⟨T x, (hTR x).mpr x.property⟩
  have hsteps (x : R) := exists_adapted_step (Q x) (Q (next x)) (hA x)
    (hR x x.property).1.2.1 (hR x x.property).2.2.1
    (hR (next x) (next x).property).2.2.1 (hU x) (hS x) (hU (next x)) (hS (next x))
    (hQ x) (hQ (next x))
  choose D hD hExp hCon hBound hBoundInv using hsteps
  exact ⟨{
    reg := R
    measurableSet_reg := hRm
    measure_reg_compl := hμR
    apply_mem_reg_iff := hTR
    K := K
    measurable_K := hKm
    one_le_K := hKone
    K_apply_le := hKT
    K_symm_apply_le := hKS
    projection := P
    measurable_projection := hPm
    projection_idem := fun x hx => (hR x hx).1.1
    projection_comm := fun x hx => (hR x hx).1.2.1
    lyapEstimates := fun x hx => (hR x hx).2.2
    finerLyapEstimates := fun x hx => (hAll x hx).2
    frame := Q
    frame_eq_of_unstable := hU
    frame_zero_of_cs := hS
    frame_lyapNorm := hQ
    norm_frame_le := fun x => (hnorm x).1
    norm_frame_symm_le := fun x => (hnorm x).2
    step := D
    step_eq := hD
    step_expand := hExp
    step_contract := hCon
    norm_step_le := hBound
    norm_step_symm_le := hBoundInv }⟩

end RenormalisationCLT.PesinCharts
