import RenormalisationCLT.Pesin.Maldonado.Proofs.HigherCutoffRemainders
import RenormalisationCLT.Pesin.Maldonado.Proofs.HigherChartHolderRemainders
import RenormalisationCLT.Pesin.Regularity.RescaledTailHolder
import RenormalisationCLT.Pesin.Unstable.SmoothCutoffHolder

/-! The Hölder exponent of the last derivative of the cut-off chart
remainders in the rescaled Lyapunov–Perron coordinates. -/

open Bundle Set Filter Function Metric Manifold MeasureTheory
open scoped ContDiff Manifold Topology NNReal

namespace RenormalisationCLT.Pesin.Maldonado

open PesinCore PesinUnstable.Charts

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [MeasurableSpace M] [BorelSpace M]
  {T : M ≃ₘ^1⟮I, I⟯ M} {μ : Measure M} {lam δ : ℝ} {du ds : ℕ}

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 120000 in
/-- Choose one radius fraction for the integer derivative bounds and
the local Hölder bound of the last derivative in rescaled coordinates. -/
theorem exists_higher_cutoff_parameters {k : ℕ} (hk : 2 ≤ k) {α : ℝ}
    (hT : Pesin.IsContMDiffHolder I I k α T) (hα : α ∈ Ioc (0 : ℝ) 1) (hδ : 0 ≤ δ)
    (C : LyapunovCharts T.toHomeomorph μ lam δ du ds) (hC : HasCollaredAffineCharts (I := I) C) :
    ∃ a ∈ Ioo (0 : ℝ) (1 / 2), ∃ H ≥ (0 : ℝ),
      (∀ x ∈ C.reg, ∀ p ∈ closedBall (0 : Coord du ds) (2 * (a * C.rad x)),
        ContDiffAt ℝ k (fun v => C.fext x v - C.lin x v) p ∧
        ∀ j : ℕ, 2 ≤ j → j ≤ k →
          ‖iteratedFDeriv ℝ j (fun v => C.fext x v - C.lin x v) p‖ ≤ H * (C.rad x)⁻¹) ∧
      (∀ x ∈ C.reg, ∀ p,
        ContDiffLocHolderAt k α (smoothCutoff (a * C.rad x) (fun v => C.fext x v - C.lin x v)) p) ∧
      ∀ x ∈ C.reg, ∀ n : ℤ, ∀ γ > 0, δ < γ →
        let f (i : ℕ) := smoothCutoff (a * C.rad (intOrbit T.toHomeomorph x (n - i - 1)))
          (fun v => C.fext (intOrbit T.toHomeomorph x (n - i - 1)) v -
            C.lin (intOrbit T.toHomeomorph x (n - i - 1)) v)
        let g (i : ℕ) (v : Coord du ds) :=
          Real.exp (γ * i) • f i (Real.exp (-(γ * (i + 1))) • v)
        ∀ R > 0, ∃ B ≥ (0 : ℝ), ∀ i,
          HolderOn (iteratedFDeriv ℝ k (g i)) (ball 0 R) B α := by
  obtain ⟨a₁, ha₁, H₁, hH₁, hInt⟩ := exists_higher_derivative_chart_remainder_bound hT.1 hδ C hC
  obtain ⟨a₂, ha₂, H₂, hH₂, hFrac⟩ := exists_holderOn_higher_chart_remainder hk hT hα hδ C hC
  let b := min a₁ a₂
  let a := b / 2
  have hb : 0 < b := lt_min ha₁.1 ha₂.1
  have ha : 0 < a := half_pos hb
  have hab : a < b := half_lt_self hb
  have hb₁ : b ≤ a₁ := min_le_left _ _
  have hb₂ : b ≤ a₂ := min_le_right _ _
  have hR (z : M) (hz : z ∈ C.reg) : 0 < a * C.rad z := mul_pos ha (C.rad_pos _ hz)
  have hInt' (z : M) (hz : z ∈ C.reg)
      (v : Coord du ds) (hv : v ∈ closedBall (0 : Coord du ds) (2 * (b * C.rad z))) :=
    hInt z hz v (closedBall_subset_closedBall
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb₁ (C.rad_pos _ hz).le) (by norm_num)) hv)
  have hFrac' (z : M) (hz : z ∈ C.reg) :
      HolderOn (iteratedFDeriv ℝ k (fun v => C.fext z v - C.lin z v))
        (closedBall (0 : Coord du ds) (2 * (b * C.rad z))) (H₂ * (C.rad z)⁻¹) α :=
    (hFrac z hz).mono (closedBall_subset_closedBall
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb₂ (C.rad_pos _ hz).le) (by norm_num)))
  have hCut (z : M) (hz : z ∈ C.reg) (v : Coord du ds) :
      ContDiffLocHolderAt k α (smoothCutoff (a * C.rad z) (fun p => C.fext z p - C.lin z p)) v := by
    refine contDiffLocHolderAt_smoothCutoff (hR _ hz) ⟨hα.1.le, hα.2⟩ ?_ v
    intro w hw
    have hw' : w ∈ ball (0 : Coord du ds) (2 * (b * C.rad z)) := by
      apply mem_ball_zero_iff.mpr
      exact (mem_closedBall_zero_iff.mp hw).trans_lt
        (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hab (C.rad_pos _ hz)) (by norm_num))
    exact ⟨(hInt' _ hz w (ball_subset_closedBall hw')).1,
      (hFrac' _ hz).locHolderAt (mul_nonneg hH₂ (inv_nonneg.mpr (C.rad_pos _ hz).le))
        (mem_of_superset (isOpen_ball.mem_nhds hw') ball_subset_closedBall)⟩
  refine ⟨a, ⟨ha, hab.trans_le (hb₁.trans ha₁.2.le)⟩, H₁, hH₁, ?_, hCut, ?_⟩
  · intro z hz v hv
    exact hInt' z hz v (closedBall_subset_closedBall
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hab.le (C.rad_pos _ hz).le) (by norm_num)) hv)
  · intro x hx n γ hγ hδγ
    let z₀ := intOrbit T.toHomeomorph x (n - 1)
    let z (i : ℕ) := intOrbit T.toHomeomorph x (n - i - 1)
    let ρ (i : ℕ) := a * C.rad (z i)
    let raw (i : ℕ) (v : Coord du ds) := C.fext (z i) v - C.lin (z i) v
    let f (i : ℕ) := smoothCutoff (ρ i) (raw i)
    have hz₀ : z₀ ∈ C.reg := intOrbit_mem_reg_higher hx _
    have hz (i : ℕ) : z i ∈ C.reg := intOrbit_mem_reg_higher hx _
    have hRad (i : ℕ) : Real.exp (-δ * i) * C.rad z₀ ≤ C.rad (z i) := by
      dsimp [z, z₀]
      rw [intOrbit_sub_nat_succ]
      exact C.rad_symm_iterate_lower hz₀ i
    have hRad' (i : ℕ) : (a * C.rad z₀) * Real.exp (-δ * i) ≤ ρ i := by
      calc
        _ = a * (Real.exp (-δ * i) * C.rad z₀) := by ring
        _ ≤ ρ i := mul_le_mul_of_nonneg_left (hRad i) ha.le
    have hRadInv (i : ℕ) : (C.rad (z i))⁻¹ ≤ (C.rad z₀)⁻¹ * Real.exp (δ * i) := by
      have hh := inv_anti₀ (mul_pos (Real.exp_pos _) (C.rad_pos _ hz₀)) (hRad i)
      rw [mul_inv, ← Real.exp_neg, neg_mul, neg_neg, mul_comm (Real.exp _)] at hh
      exact hh
    have hF (i : ℕ) (v : Coord du ds) : ContDiffLocHolderAt k α (f i) v := hCut _ (hz i) v
    have hEq (i : ℕ) : EqOn (f i) (raw i) (ball 0 (ρ i)) :=
      fun v hv => smoothCutoff_eq (hR _ (hz i)) (mem_ball_zero_iff.mp hv).le
    let B := H₂ * (C.rad z₀)⁻¹
    have hB : 0 ≤ B := mul_nonneg hH₂ (inv_nonneg.mpr (C.rad_pos _ hz₀).le)
    have hRaw (i : ℕ) :
        HolderOn (iteratedFDeriv ℝ k (raw i)) (ball 0 (ρ i)) (B * Real.exp (δ * i)) α := by
      refine ((hFrac' _ (hz i)).mono ?_).mono_const ?_
      · exact ball_subset_closedBall.trans (closedBall_subset_closedBall (by
          nlinarith only [mul_lt_mul_of_pos_right hab (C.rad_pos _ (hz i)), hR _ (hz i)]))
      · calc
          _ ≤ H₂ * ((C.rad z₀)⁻¹ * Real.exp (δ * i)) :=
            mul_le_mul_of_nonneg_left (hRadInv i) hH₂
          _ = _ := by dsimp [B]; ring
    exact exists_uniform_rescaled_holder_of_tempered_radius hk hγ hδγ hδγ hα
      (hR _ hz₀) hRad' hF hB hEq hRaw

end RenormalisationCLT.Pesin.Maldonado
