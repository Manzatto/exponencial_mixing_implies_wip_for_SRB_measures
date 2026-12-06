import RenormalisationCLT.Pesin.Maldonado.Proofs.GoodBoxesPlaqueUniqueness
import RenormalisationCLT.Pesin.Maldonado.Proofs.UnstableOrbits

/-! Local saturation of a seed plaque inside a single box. -/

open Bundle MeasureTheory Metric Set
open scoped Manifold

namespace RenormalisationCLT.Pesin.Maldonado

variable {M : Type*} [MetricSpace M] [MeasurableSpace M]
  {T : M ≃ₜ M} {μ : Measure M} {du ds : ℕ} {lam δ γ : ℝ}
  (C : LyapunovCharts T μ lam δ du ds)

/-- A plaque of coordinate radius proportional to the regular chart radius
has a uniform backward separation bound in the manifold metric. -/
theorem dist_symm_iterate_center_le_of_localUnstable_mul_rad
    (hδγ : δ ≤ γ)
    (hNorm : ∀ x ∈ C.reg, ∀ p ∈ C.chartUnstable x, ‖p‖ = ‖p.1‖)
    (hBack : ∀ x ∈ C.reg, ∀ u ∈ C.chartUnstable x, ∀ v ∈ C.chartUnstable x, ∀ n : ℕ,
      ‖C.bwd x n u - C.bwd x n v‖ ≤ Real.exp (-γ * n) * ‖u - v‖)
    {ρ : ℝ} (hρ : ρ ≤ 5 / 7) {x y : M} (hx : x ∈ C.reg)
    (hy : y ∈ C.localUnstable x (ρ * C.rad x)) (n : ℕ) :
    dist ((⇑T.symm)^[n] y) ((⇑T.symm)^[n] x) ≤ ρ * Real.exp (-(γ - δ) * n) := by
  obtain ⟨p, hp, rfl⟩ := hy
  have hr : 0 < C.rad x := C.rad_pos _ hx
  have hpNorm : ‖p‖ ≤ ρ * C.rad x := ((hNorm x hx p hp.1).trans_lt hp.2).le
  have hpSmall : ‖p‖ ≤ 5 * C.rad x / 7 := by
    refine hpNorm.trans ?_
    calc
      _ ≤ (5 / 7) * C.rad x := mul_le_mul_of_nonneg_right hρ hr.le
      _ = _ := by ring
  have hZero : (0 : Coord du ds) ∈ C.chartUnstable x :=
    ⟨0, fun n => by rw [bwd_zero_of_chart C x n]; simp⟩
  have h := dist_symm_iterate_chart_plaque_le C hr hδγ
    (show x ∈ C.pesinSet (C.rad x) from ⟨hx, le_rfl⟩) hp.1 hZero hpSmall
    (by simpa only [norm_zero] using (show 0 ≤ 5 * C.rad x / 7 by positivity))
    (hBack x hx) (i := n)
  rw [C.chart_zero x hx, sub_zero] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
  rwa [← div_eq_inv_mul, div_le_iff₀ hr]

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [hRiem : IsRiemannianManifold I M]

include hRiem in
/-- If the part of a regular unstable plaque in an open box lies well inside
the plaque disk, membership in that part is constant along sufficiently
small local unstable disks within the box. -/
theorem localUnstable_inter_mem_iff_of_localUnstable_mul_rad
    (hδ : 0 ≤ δ) (hGap : 3 * δ ≤ γ) (hRate : lam / 2 ≤ γ - 2 * δ)
    (hNorm : ∀ x ∈ C.reg, ∀ p ∈ C.chartUnstable x, ‖p‖ = ‖p.1‖)
    (hBack : ∀ x ∈ C.reg, ∀ u ∈ C.chartUnstable x, ∀ v ∈ C.chartUnstable x, ∀ n : ℕ,
      ‖C.bwd x n u - C.bwd x n v‖ ≤ Real.exp (-γ * n) * ‖u - v‖)
    {τ ρ : ℝ} (hτ : 0 < τ) (hρ : 0 ≤ ρ) (hρBound : ρ ≤ 5 / 7) (hρSmall : 2 * ρ < τ ^ 2 / 4)
    {z : M} (hz : z ∈ C.pesinSet τ) {B : Set M}
    (hInside : C.localUnstable z τ ∩ B ⊆ C.localUnstable z (ρ * C.rad z))
    {x y : M} (hx : x ∈ C.reg) (hxB : x ∈ B) (hyB : y ∈ B)
    (hy : y ∈ C.localUnstable x (ρ * C.rad x)) :
    x ∈ C.localUnstable z τ ∩ B ↔ y ∈ C.localUnstable z τ ∩ B := by
  have hδγ : δ ≤ γ := by linarith
  have hxy := dist_symm_iterate_center_le_of_localUnstable_mul_rad C hδγ hNorm hBack hρBound hx hy
  constructor
  · intro h
    refine ⟨mem_localUnstable_of_backward_dist_le (I := I) C hτ hδ hGap hRate
      (by positivity : 0 ≤ 2 * ρ) hρSmall hz (hBack z hz.1) ?_, hyB⟩
    intro n
    refine (dist_triangle _ ((⇑T.symm)^[n] x) _).trans ?_
    have hxz := dist_symm_iterate_center_le_of_localUnstable_mul_rad C hδγ hNorm hBack
      hρBound hz.1 (hInside h) n
    rw [show 2 * ρ * Real.exp (-(γ - δ) * n) =
      ρ * Real.exp (-(γ - δ) * n) + ρ * Real.exp (-(γ - δ) * n) by ring]
    exact add_le_add (hxy n) hxz
  · intro h
    refine ⟨mem_localUnstable_of_backward_dist_le (I := I) C hτ hδ hGap hRate
      (by positivity : 0 ≤ 2 * ρ) hρSmall hz (hBack z hz.1) ?_, hxB⟩
    intro n
    refine (dist_triangle _ ((⇑T.symm)^[n] y) _).trans ?_
    have hyz := dist_symm_iterate_center_le_of_localUnstable_mul_rad C hδγ hNorm hBack
      hρBound hz.1 (hInside h) n
    rw [show 2 * ρ * Real.exp (-(γ - δ) * n) =
      ρ * Real.exp (-(γ - δ) * n) + ρ * Real.exp (-(γ - δ) * n) by ring]
    exact add_le_add (by rw [dist_comm]; exact hxy n) hyz

end RenormalisationCLT.Pesin.Maldonado
