import RenormalisationCLT.Pesin.Maldonado.Proofs.SRBDensityPlaqueContraction
import RenormalisationCLT.Pesin.Maldonado.Proofs.SRBDensitySeedBoundaries

/-! From a leafwise seed clearance to neighborhoods in the increasing partition. -/

open Function MeasureTheory Metric Set

namespace RenormalisationCLT.Pesin.Maldonado

open SRBDensityAux

variable {M : Type*} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
  {T : M ≃ₜ M} {μ : Measure M} {du ds : ℕ} {lam δ κ : ℝ}

/-- The increasing atoms along almost every backward orbit contain local
unstable disks with a common tempered lower bound on their radii. -/
theorem ae_exists_tempered_localUnstable_subset_backwardJoin_atom
    (C : LyapunovCharts T μ lam δ du ds) (hμ : MeasurePreserving T μ μ)
    (P : Pesin.MeasurablePartition M) (w : M → ℝ) (hw : Measurable w)
    {K : ℝ} (hK : 0 ≤ K) (hMass : ∀ t > 0, μ {x | w x < t} ≤ ENNReal.ofReal (K * t))
    {a₀ : ℝ} (ha₀ : a₀ ∈ Ioc 0 1)
    {ε : ℝ} (hε : 0 < ε) (hGap : δ + ε ≤ κ)
    (hNorm : ∀ x ∈ C.reg, ∀ p ∈ C.chartUnstable x, ‖p‖ = ‖p.1‖)
    (hBack : ∀ x ∈ C.reg, ∀ r ≤ C.rad x, ∀ n : ℕ, (⇑T.symm)^[n] '' C.localUnstable x r ⊆
      C.localUnstable ((⇑T.symm)^[n] x) (Real.exp (-κ * n) * r))
    (hSeed : ∀ᵐ x ∂μ, C.localUnstable x (a₀ * C.rad x) ∩ ball x (w x) ⊆ P.atom x) :
    ∀ᵐ x ∂μ, ∃ A > 0, ∀ k : ℕ,
      C.localUnstable ((⇑T.symm)^[k] x) (A * Real.exp (-(δ + ε) * k)) ⊆
        (P.backwardJoin T.toMeasurableEquiv).atom ((⇑T.symm)^[k] x) := by
  let e := T.toMeasurableEquiv
  have hInv : MeasurePreserving T.symm μ μ := hμ.symm e
  let Seed (x : M) := C.localUnstable x (a₀ * C.rad x) ∩ ball x (w x) ⊆ P.atom x
  have hSeedOrbit : ∀ᵐ x ∂μ, ∀ n : ℕ,
      let z := (⇑T.symm)^[n] x
      C.localUnstable z (a₀ * C.rad z) ∩ ball z (w z) ⊆ P.atom z := by
    apply ae_all_iff.mpr
    intro n
    have h : ∀ᵐ x ∂(μ.map ((⇑T.symm)^[n])), Seed x := by
      rw [(hInv.iterate n).map_eq]
      exact hSeed
    exact ae_of_ae_map (hInv.iterate n).measurable.aemeasurable h
  have hReg : ∀ᵐ x ∂μ, x ∈ C.reg := by
    rw [ae_iff]
    exact C.measure_reg_compl
  filter_upwards [hReg, hSeedOrbit, ae_exists_tempered_radius_of_linear_margin hInv hw hK hε hMass]
    with x hx hSeedX hW
  obtain ⟨a, ha, hMargin⟩ := hW
  let A := C.rad x * min a₀ a
  have hA : 0 < A := mul_pos (C.rad_pos _ hx) (lt_min ha₀.1 ha)
  have hMono (z : M) : Monotone (C.localUnstable z) := by
    intro r s hrs
    exact image_mono fun _ hp => ⟨hp.1, hp.2.trans_le hrs⟩
  have hAll (n : ℕ) :
      let z := (⇑T.symm)^[n] x
      let b := A * Real.exp (-(δ + ε) * n)
      b ≤ C.rad z ∧ C.localUnstable z b ⊆ P.atom z := by
    let z := (⇑T.symm)^[n] x
    let b := A * Real.exp (-(δ + ε) * n)
    have hz : z ∈ C.reg := C.symm_iterate_mem_reg hx n
    have hr : 0 < C.rad z := C.rad_pos _ hz
    have hB : b = (Real.exp (-δ * n) * C.rad x) * (min a₀ a * Real.exp (-ε * n)) := by
      rw [show b = (C.rad x * min a₀ a) * Real.exp (-(δ + ε) * n) from rfl,
        show -(δ + ε) * (n : ℝ) = -δ * n + -ε * n by ring, Real.exp_add]
      ring
    have hScale : min a₀ a * Real.exp (-ε * n) ≤ a₀ := by
      calc
        _ ≤ a₀ * Real.exp (-ε * n) := mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.exp_pos _).le
        _ ≤ a₀ := mul_le_of_le_one_right ha₀.1.le (Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hε.le) (Nat.cast_nonneg n)))
    have hBW : min a₀ a * Real.exp (-ε * n) ≤ w z :=
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.exp_pos _).le).trans (hMargin n)
    have hR := C.rad_symm_iterate_lower hx n
    have hTempPos : 0 ≤ min a₀ a * Real.exp (-ε * n) :=
      mul_nonneg (le_min ha₀.1.le ha.le) (Real.exp_pos _).le
    have hbSeed : b ≤ a₀ * C.rad z := by
      rw [hB, mul_comm a₀]
      exact (mul_le_mul_of_nonneg_right hR hTempPos).trans
        (mul_le_mul_of_nonneg_left hScale hr.le)
    have hbRad : b ≤ C.rad z := hbSeed.trans (mul_le_of_le_one_left hr.le ha₀.2)
    have hbW : b ≤ C.rad z * w z := by
      rw [hB]
      exact (mul_le_mul_of_nonneg_right hR hTempPos).trans (mul_le_mul_of_nonneg_left hBW hr.le)
    refine ⟨hbRad, fun y hy => ?_⟩
    obtain ⟨p, hp, rfl⟩ := hy
    have hpIn : p ∈ ball (0 : Coord du ds) (C.rad z) :=
      mem_ball_zero_iff.mpr ((hNorm z hz p hp.1).trans_lt (hp.2.trans_le hbRad))
    have hP : ‖p‖ < C.rad z * w z := (hNorm z hz p hp.1).trans_lt (hp.2.trans_le hbW)
    apply hSeedX n
    refine ⟨hMono z hbSeed (mem_image_of_mem _ hp), ?_⟩
    change dist (C.chart z p) z < w z
    calc
      dist (C.chart z p) z = dist (C.chart z p) (C.chart z 0) :=
        congrArg (dist (C.chart z p)) (C.chart_zero z hz).symm
      _ ≤ (C.rad z)⁻¹ * ‖p‖ := by
        simpa only [dist_zero_right] using C.dist_chart_le z hz p hpIn 0 (mem_ball_self hr)
      _ < w z := by
        rw [← div_eq_inv_mul, div_lt_iff₀ hr, mul_comm (w z)]
        exact hP
  refine ⟨A, hA, fun k y hy => (P.mem_backwardJoin_atom_iff e _ _).mpr ?_⟩
  intro n
  change (⇑T.symm)^[n] y ∈ P.atom ((⇑T.symm)^[n] ((⇑T.symm)^[k] x))
  rw [← Function.iterate_add_apply]
  apply (hAll (n + k)).2
  have h := hBack _ (C.symm_iterate_mem_reg hx k) _ (hAll k).1 n (mem_image_of_mem _ hy)
  rw [← Function.iterate_add_apply] at h
  refine hMono _ ?_ h
  calc
    Real.exp (-κ * n) * (A * Real.exp (-(δ + ε) * k)) ≤
        Real.exp (-(δ + ε) * n) * (A * Real.exp (-(δ + ε) * k)) :=
      mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hGap) (Nat.cast_nonneg n)))
        (mul_nonneg hA.le (Real.exp_pos _).le)
    _ = A * Real.exp (-(δ + ε) * (n + k : ℕ)) := by
      rw [Nat.cast_add, mul_add, Real.exp_add]
      ring

/-- A seed atom that contains a fixed fraction of the local leaf before
its ambient boundary yields a positive unstable neighborhood in the join. -/
theorem ae_exists_localUnstable_subset_backwardJoin_atom_of_seed_scale
    (C : LyapunovCharts T μ lam δ du ds) (hμ : MeasurePreserving T μ μ)
    (P : Pesin.MeasurablePartition M) (w : M → ℝ) (hw : Measurable w)
    {K : ℝ} (hK : 0 ≤ K) (hMass : ∀ t > 0, μ {x | w x < t} ≤ ENNReal.ofReal (K * t))
    {a₀ : ℝ} (ha₀ : a₀ ∈ Ioc 0 1) (hGap : δ < κ)
    (hNorm : ∀ x ∈ C.reg, ∀ p ∈ C.chartUnstable x, ‖p‖ = ‖p.1‖)
    (hBack : ∀ x ∈ C.reg, ∀ r ≤ C.rad x, ∀ n : ℕ, (⇑T.symm)^[n] '' C.localUnstable x r ⊆
      C.localUnstable ((⇑T.symm)^[n] x) (Real.exp (-κ * n) * r))
    (hSeed : ∀ᵐ x ∂μ, C.localUnstable x (a₀ * C.rad x) ∩ ball x (w x) ⊆ P.atom x) :
    ∀ᵐ x ∂μ, ∃ r > 0, C.localUnstable x r ⊆ (P.backwardJoin T.toMeasurableEquiv).atom x := by
  have h := ae_exists_tempered_localUnstable_subset_backwardJoin_atom C hμ P w hw hK hMass
    ha₀ (half_pos (sub_pos.mpr hGap)) (show δ + (κ - δ) / 2 ≤ κ by linarith)
    hNorm hBack hSeed
  filter_upwards [h] with x hx
  obtain ⟨A, hA, hN⟩ := hx
  exact ⟨A, hA, by simpa only [Nat.cast_zero, mul_zero, Real.exp_zero, mul_one,
    Function.iterate_zero_apply] using hN 0⟩

/-- The seed criterion when the whole local plaque is available up to the
ambient boundary clearance. -/
theorem ae_exists_localUnstable_subset_backwardJoin_atom
    (C : LyapunovCharts T μ lam δ du ds) (hμ : MeasurePreserving T μ μ)
    (P : Pesin.MeasurablePartition M) (w : M → ℝ) (hw : Measurable w)
    {K : ℝ} (hK : 0 ≤ K) (hMass : ∀ t > 0, μ {x | w x < t} ≤ ENNReal.ofReal (K * t))
    (hGap : δ < κ)
    (hNorm : ∀ x ∈ C.reg, ∀ p ∈ C.chartUnstable x, ‖p‖ = ‖p.1‖)
    (hBack : ∀ x ∈ C.reg, ∀ r ≤ C.rad x, ∀ n : ℕ, (⇑T.symm)^[n] '' C.localUnstable x r ⊆
      C.localUnstable ((⇑T.symm)^[n] x) (Real.exp (-κ * n) * r))
    (hSeed : ∀ᵐ x ∂μ, C.localUnstable x (C.rad x) ∩ ball x (w x) ⊆ P.atom x) :
    ∀ᵐ x ∂μ, ∃ r > 0, C.localUnstable x r ⊆ (P.backwardJoin T.toMeasurableEquiv).atom x :=
  ae_exists_localUnstable_subset_backwardJoin_atom_of_seed_scale C hμ P w hw hK hMass
    ⟨zero_lt_one, le_rfl⟩ hGap hNorm hBack (by simpa only [one_mul] using hSeed)

end RenormalisationCLT.Pesin.Maldonado
