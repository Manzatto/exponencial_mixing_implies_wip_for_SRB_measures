import RenormalisationCLT.Pesin.Maldonado.Proofs.SRBDensitySeedPatch
import RenormalisationCLT.Pesin.Defs.SRB
import RenormalisationCLT.Pesin.Maldonado.Proofs.SRBDensityDynamics

/-! Forward images of tempered unstable neighborhoods exhaust backward-close points. -/

open Bundle Filter Function Manifold MeasureTheory Metric Set
open scoped Manifold Topology

namespace RenormalisationCLT.Pesin.Maldonado

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [MeasurableSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [hRiem : IsRiemannianManifold I M]
  {T : M ≃ₜ M} {μ : Measure M} {du ds : ℕ} {lam δ γ : ℝ}

include hRiem in
/-- A point that converges backwards at the uniform unstable rate eventually
belongs to the forward images of every tempered sequence of unstable
neighborhoods of the backward centers. -/
theorem eventually_mem_forward_image_of_tempered_unstable
    (C : LyapunovCharts T μ lam δ du ds) (P : MeasurablePartition M)
    {x y : M} (hx : x ∈ C.reg) (hδ : 0 ≤ δ)
    (hGap : 3 * δ < γ) (hRate : lam / 2 ≤ γ - 2 * δ)
    (hBack : ∀ x ∈ C.reg, ∀ u ∈ C.chartUnstable x, ∀ v ∈ C.chartUnstable x, ∀ n : ℕ,
      ‖C.bwd x n u - C.bwd x n v‖ ≤ Real.exp (-γ * n) * ‖u - v‖)
    {A D ε : ℝ} (hA : 0 < A) (hD : 0 ≤ D) (hε : ε < γ - 2 * δ)
    (hNear : ∀ᶠ n : ℕ in atTop, dist ((⇑T.symm)^[n] y) ((⇑T.symm)^[n] x) ≤
      D * Real.exp (-(γ - δ) * n))
    (hNhd : ∀ n : ℕ, C.localUnstable ((⇑T.symm)^[n] x) (A * Real.exp (-ε * n)) ⊆
      P.atom ((⇑T.symm)^[n] x)) :
    ∀ᶠ n : ℕ in atTop, y ∈ (⇑T)^[n] '' P.atom ((⇑T.symm)^[n] x) := by
  let z (n : ℕ) := (⇑T.symm)^[n] x
  let w (n : ℕ) := (⇑T.symm)^[n] y
  let d (n : ℕ) := D * Real.exp (-(γ - δ) * n)
  have hr := C.rad_pos _ hx
  have hDecay {c : ℝ} (hc : 0 < c) (k : ℝ) :
      Tendsto (fun n : ℕ => k * Real.exp (-(c * n))) atTop (𝓝 0) := by
    have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop hc)
    simpa only [Function.comp_def, mul_zero] using h.const_mul k
  have hSmall : ∀ᶠ n : ℕ in atTop,
      D * Real.exp (-((γ - 3 * δ) * n)) < C.rad x ^ 2 / 4 :=
    (hDecay (sub_pos.mpr hGap) D).eventually_lt_const (by positivity)
  have hMargin : ∀ᶠ n : ℕ in atTop,
      (C.rad x)⁻¹ * D * Real.exp (-((γ - 2 * δ - ε) * n)) < A :=
    (hDecay (sub_pos.mpr hε) ((C.rad x)⁻¹ * D)).eventually_lt_const hA
  obtain ⟨N, hNear⟩ := eventually_atTop.mp hNear
  filter_upwards [hSmall, hMargin, eventually_ge_atTop N] with n hn hm hNn
  have hz : z n ∈ C.reg := C.symm_iterate_mem_reg hx n
  have hrz : 0 < C.rad (z n) := C.rad_pos _ hz
  have hLower : Real.exp (-δ * n) * C.rad x ≤ C.rad (z n) :=
    C.rad_symm_iterate_lower hx n
  have hDsmall : d n < C.rad (z n) ^ 2 / 4 := by
    calc
      d n = Real.exp (-(2 * δ * n)) * (D * Real.exp (-((γ - 3 * δ) * n))) := by
        dsimp [d]
        rw [mul_left_comm, ← Real.exp_add]
        congr 2
        ring
      _ < Real.exp (-(2 * δ * n)) * (C.rad x ^ 2 / 4) :=
        mul_lt_mul_of_pos_left hn (Real.exp_pos _)
      _ = (Real.exp (-δ * n) * C.rad x) ^ 2 / 4 := by
        rw [mul_pow, pow_two (Real.exp (-δ * n)), ← Real.exp_add,
          show -δ * (n : ℝ) + -δ * n = -(2 * δ * n) by ring]
        ring
      _ ≤ _ := div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (mul_nonneg (Real.exp_pos _).le hr.le) hLower 2) (by norm_num)
  have hRad : (C.rad (z n))⁻¹ ≤ (C.rad x)⁻¹ * Real.exp (δ * n) := by
    calc
      _ ≤ (Real.exp (-δ * n) * C.rad x)⁻¹ :=
        inv_anti₀ (mul_pos (Real.exp_pos _) hr) hLower
      _ = _ := by rw [mul_inv, ← Real.exp_neg, neg_mul, neg_neg, mul_comm]
  have hDmargin : (C.rad (z n))⁻¹ * d n < A * Real.exp (-ε * n) := by
    calc
      _ ≤ ((C.rad x)⁻¹ * Real.exp (δ * n)) * d n :=
        mul_le_mul_of_nonneg_right hRad (mul_nonneg hD (Real.exp_pos _).le)
      _ = Real.exp (-ε * n) * ((C.rad x)⁻¹ * D * Real.exp (-((γ - 2 * δ - ε) * n))) := by
        dsimp [d]
        have he : Real.exp (δ * n) * Real.exp (-(γ - δ) * n) =
            Real.exp (-ε * n) * Real.exp (-((γ - 2 * δ - ε) * n)) := by
          rw [← Real.exp_add, ← Real.exp_add]
          congr 1
          ring
        calc
          _ = ((C.rad x)⁻¹ * D) * (Real.exp (δ * n) * Real.exp (-(γ - δ) * n)) := by ring
          _ = _ := by rw [he]; ring
      _ < _ := by simpa only [mul_comm] using mul_lt_mul_of_pos_left hm (Real.exp_pos (-ε * n))
  have hZero : (0 : Coord du ds) ∈ C.chartUnstable (z n) :=
    ⟨0, fun j => by rw [bwd_zero_of_chart C (z n) j]; simp⟩
  have hNear' (j : ℕ) : dist ((⇑T.symm)^[j] (w n)) ((⇑T.symm)^[j] (z n)) ≤
      d n * Real.exp (-(γ - δ) * j) := by
    dsimp only [w, z, d]
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply,
      mul_assoc, ← Real.exp_add, show -(γ - δ) * (n : ℝ) + -(γ - δ) * j =
        -(γ - δ) * (j + n : ℕ) by push_cast; ring]
    exact hNear _ (hNn.trans (Nat.le_add_left n j))
  obtain ⟨q, _, hq, hqD, hqEq⟩ := chartUnstable_of_approaches_chart_plaque (I := I)
    C hrz hδ hGap.le hRate (show 0 ≤ d n from mul_nonneg hD (Real.exp_pos _).le) hDsmall
    (show z n ∈ C.pesinSet (C.rad (z n)) from ⟨hz, le_rfl⟩) hZero
    (by rw [norm_zero]; positivity) (hBack _ hz)
    (by simpa only [C.chart_zero _ hz] using hNear')
  have hw : w n ∈ C.localUnstable (z n) (A * Real.exp (-ε * n)) := by
    rw [sub_zero] at hqD
    exact ⟨q, ⟨hq, (norm_fst_le q).trans_lt (hqD.trans_lt hDmargin)⟩, hqEq⟩
  have hRight : RightInverse (⇑T.symm) (⇑T) := T.apply_symm_apply
  exact ⟨w n, hNhd n hw, hRight.iterate n y⟩

include hRiem in
/-- Tempered unstable neighborhoods in the increasing atoms exhaust the
whole unstable leaf under forward translation. -/
theorem ae_globalUnstable_exhaust_of_tempered_atoms [BorelSpace M]
    (C : LyapunovCharts T μ lam δ du ds) (P : MeasurablePartition M)
    (hδ : 0 ≤ δ) (hGap : 3 * δ < γ) (hRate : lam / 2 ≤ γ - 2 * δ)
    (hBack : ∀ x ∈ C.reg, ∀ u ∈ C.chartUnstable x, ∀ v ∈ C.chartUnstable x, ∀ n : ℕ,
      ‖C.bwd x n u - C.bwd x n v‖ ≤ Real.exp (-γ * n) * ‖u - v‖)
    {ε q : ℝ} (hε : ε < γ - 2 * δ) (hq : γ - δ ≤ q)
    (hDecay : ∀ᵐ x ∂μ, ∀ y ∈ globalUnstable T x, ∃ D ≥ 0, ∀ᶠ n : ℕ in atTop,
      dist ((⇑T.symm)^[n] y) ((⇑T.symm)^[n] x) ≤ D * Real.exp (-(q * n)))
    (hNhd : ∀ᵐ x ∂μ, ∃ A > 0, ∀ n : ℕ,
      C.localUnstable ((⇑T.symm)^[n] x) (A * Real.exp (-ε * n)) ⊆
        P.atom ((⇑T.symm)^[n] x)) :
    ∀ᵐ x ∂μ, ∀ y ∈ globalUnstable T x, ∀ᶠ n : ℕ in atTop,
      y ∈ (P.pullback (T.symm.continuous.measurable.iterate n)).atom x := by
  have hReg : ∀ᵐ x ∂μ, x ∈ C.reg := ae_iff.mpr C.measure_reg_compl
  filter_upwards [hReg, hDecay, hNhd] with x hx hDx hNx
  intro y hy
  obtain ⟨D, hD, hNear⟩ := hDx y hy
  obtain ⟨A, hA, hN⟩ := hNx
  have hNear' : ∀ᶠ n : ℕ in atTop, dist ((⇑T.symm)^[n] y) ((⇑T.symm)^[n] x) ≤
      D * Real.exp (-(γ - δ) * n) := hNear.mono fun n hn => by
    simpa only [neg_mul] using hn.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg n)))) hD)
  refine (eventually_mem_forward_image_of_tempered_unstable (I := I)
    C P (y := y) hx hδ hGap hRate hBack hA hD hε hNear' hN).mono ?_
  rintro n ⟨z, hz, rfl⟩
  change (⇑T.symm)^[n] ((⇑T)^[n] z) ∈ P.atom ((⇑T.symm)^[n] x)
  have hInv : LeftInverse (⇑T.symm) (⇑T) := T.symm_apply_apply
  rwa [hInv.iterate n z]

end RenormalisationCLT.Pesin.Maldonado
