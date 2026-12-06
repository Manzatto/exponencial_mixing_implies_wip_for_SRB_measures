import RenormalisationCLT.Pesin.Maldonado.Proofs.UnstableAssembly
import RenormalisationCLT.Pesin.Maldonado.Proofs.HigherCutoffRemainders
import RenormalisationCLT.Pesin.Regularity.RescaledNonlinearRegularity
import RenormalisationCLT.Pesin.Unstable.LeafParamHigher

/-! Geometric realization of a dominated graph with a smaller smooth truncation. -/

open Set Filter Topology Metric MeasureTheory Bundle
open scoped ContDiff Manifold NNReal

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado

open PesinCore PesinCore.DominatedSystem PesinUnstable

variable {M : Type*} [MetricSpace M] [MeasurableSpace M]
  {T : M ≃ₜ M} {μ : Measure M} {lam δ : ℝ} {du ds : ℕ}
  {C : LyapunovCharts T μ lam δ du ds} {x : M}

/-- Truncation keeps the two linear blocks and coincides with the original
chart dynamics on the ball where the bump is identically one. -/
theorem exists_cutoff_dominatedSystem_along_orbit (hx : x ∈ C.reg) {α : ℝ} (hα : 0 < α) :
    ∃ S : DominatedSystem (Eu du) (Eu ds),
      S.a = lam - δ ∧ S.b = δ ∧ S.δ = (1 + 2 * bumpC1nn (Coord du ds)) * δ.toNNReal ∧
      (∀ k, S.h k = smoothCutoff (α * C.rad (intOrbit T x k))
        (fun p => C.fext (intOrbit T x k) p - C.lin (intOrbit T x k) p)) ∧
      ∀ k p, ‖p‖ ≤ α * C.rad (intOrbit T x k) → S.F k p = C.fext (intOrbit T x k) p := by
  obtain ⟨S₀, ha, hb, hδ, hF, hh⟩ := exists_dominatedSystem_along_orbit C hx
  have hC (k : ℤ) : ContDiff ℝ 1 (S₀.h k) := by
    rw [show S₀.h k = _ from funext (hh k)]
    exact (C.contDiff_fext _).sub (C.lin _).contDiff
  have hr (k : ℤ) : 0 < α * C.rad (intOrbit T x k) :=
    mul_pos hα (C.rad_pos _ (intOrbit_reg C hx k))
  let S : DominatedSystem (Eu du) (Eu ds) :=
    { S₀ with
      δ := (1 + 2 * bumpC1nn (Coord du ds)) * S₀.δ
      h := fun k => smoothCutoff (α * C.rad (intOrbit T x k)) (S₀.h k)
      h_zero := fun k => smoothCutoff_zero (S₀.h_zero k)
      h_lip := fun k => lipschitzWith_smoothCutoff (hr k) (fun _ _ => (hC k).contDiffAt) (S₀.h_zero k)
        (fun p _ => norm_fderiv_le_of_lipschitz ℝ (S₀.h_lip k) (x₀ := p)) }
  refine ⟨S, ha, hb, ?_, ?_, ?_⟩
  · change (1 + 2 * bumpC1nn (Coord du ds)) * S₀.δ = _
    rw [hδ]
  · intro k
    change smoothCutoff _ (S₀.h k) = _
    rw [show S₀.h k = _ from funext (hh k)]
  · intro k p hp
    have heq : S.h k p = S₀.h k p := smoothCutoff_eq (hr k) hp
    have hSame : S.F k p = S₀.F k p := by
      unfold DominatedSystem.F
      rw [heq]
    exact hSame.trans (congrFun (hF k) p)

/-- The small backward radii stay inside both the original chart and the
region where the new system realizes the original dynamics. -/
theorem realizes_cutoff_unstableRadii (hδ : 0 ≤ δ) (hx : x ∈ C.reg)
    {α : ℝ} (hα : α ≤ 1) {S : DominatedSystem (Eu du) (Eu ds)} (r : S.Rate)
    (hF : ∀ k p, ‖p‖ ≤ α * C.rad (intOrbit T x k) → S.F k p = C.fext (intOrbit T x k) p) :
    RealizesOnBackwardRadii r T.toEquiv (fun k => C.chart (intOrbit T x k))
      (fun k => α * unstableRadii C x k) := by
  intro k p hp
  dsimp only
  have hk : -((k : ℤ) + 1) = -((k + 1 : ℕ) : ℤ) := by push_cast; ring
  have hα₀ : 0 ≤ α := by
    have hr := unstableRadii_pos hx (k + 1)
    exact (pos_of_mul_pos_left ((norm_nonneg _).trans_lt hp) hr.le).le
  have hSmall : ‖p‖ ≤ α * C.rad (intOrbit T x (-((k : ℤ) + 1))) := by
    rw [hk, intOrbit_neg_nat]
    exact hp.le.trans (mul_le_mul_of_nonneg_left (unstableRadii_le_rad hδ hx _) hα₀)
  rw [hF _ _ hSmall, hk, intOrbit_neg_nat, intOrbit_neg_nat]
  have hp' : p ∈ ball (0 : Coord du ds) (C.rad ((⇑T.symm)^[k + 1] x)) :=
    mem_ball_zero_iff.mpr (hp.trans_le ((mul_le_of_le_one_left (unstableRadii_pos hx _).le hα).trans
      (unstableRadii_le_rad hδ hx _)))
  have h := (C.chart_fext _ (C.symm_iterate_mem_reg hx (k + 1)) p hp').2
  have hStep : T ((⇑T.symm)^[k + 1] x) = (⇑T.symm)^[k] x := by
    rw [Function.iterate_succ_apply', T.apply_symm_apply]
  rw [hStep] at h
  exact h.symm

theorem cutoff_unstableRadii_slow {α : ℝ} (hα : 0 ≤ α) (hx : x ∈ C.reg) (k : ℕ) :
    Real.exp (-δ) * (α * unstableRadii C x k) ≤ α * unstableRadii C x (k + 1) := by
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (unstableRadii_slow hx k) hα

private theorem unstableSet_eq_of_ordered_rates {S : DominatedSystem (Eu du) (Eu ds)}
    (r₀ r : S.Rate) (hr : r₀.γ ≤ r.γ) (n : ℤ) :
    S.unstableSet r₀.γ n = S.unstableSet r.γ n := by
  have hsub : S.unstableSet r.γ n ⊆ S.unstableSet r₀.γ n := by
    rintro p ⟨z, hzero, hstep, K, hK⟩
    have hK₀ : 0 ≤ K := (norm_nonneg _).trans (by simpa using hK 0)
    refine ⟨z, hzero, hstep, K, fun k => (hK k).trans ?_⟩
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (neg_le_neg (mul_le_mul_of_nonneg_right hr (by positivity)))) hK₀
  refine Subset.antisymm (fun p hp => ?_) hsub
  have h := hsub (S.mem_unstableSet_graph r n p.1)
  have heq := (S.mem_unstableSet_iff r₀ n _).mp hp
  have heq' : graphMap r n p.1 = graphMap r₀ n p.1 := (S.mem_unstableSet_iff r₀ n _).mp h
  exact (S.mem_unstableSet_iff r n _).mpr (heq.trans heq'.symm)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [hRiem : IsRiemannianManifold I M]

include hRiem in
set_option maxHeartbeats 700000 in
/-- Once a backward tail is inside the smaller charts, it solves both chart
systems. The two admissible rates detect the same unstable graph. -/
theorem range_leafParamOnCutoffRadii (hδ : 0 ≤ δ) (hx : x ∈ C.reg)
    {α c : ℝ} (hα : 0 < α) (hα₁ : α ≤ 1) (hc : 2 * δ < c)
    {S : DominatedSystem (Eu du) (Eu ds)} (r₀ r : S.Rate)
    (hγ : r₀.γ ≤ c - δ) (hfast : r₀.γ ≤ r.γ) (hr : δ < r.γ)
    (hF : ∀ k p, ‖p‖ ≤ α * C.rad (intOrbit T x k) → S.F k p = C.fext (intOrbit T x k) p)
    (hRate : ∀ y ∈ Pesin.globalUnstable T x, ∀ᶠ n : ℕ in atTop,
      dist ((⇑T.symm)^[n] x) ((⇑T.symm)^[n] y) ≤ Real.exp (-(c * n))) :
    range (leafParamOnRadii r T.toEquiv (fun k => C.chart (intOrbit T x k))
      (fun k => α * unstableRadii C x k)) = Pesin.globalUnstable T x := by
  let Φ (k : ℤ) : Coord du ds → M := C.chart (intOrbit T x k)
  let ρ (k : ℕ) := α * unstableRadii C x k
  let P := leafParamOnRadii r T.toEquiv Φ ρ
  have hρ : 0 < ρ 0 := mul_pos hα (unstableRadii_pos hx 0)
  have hslow := cutoff_unstableRadii_slow hα.le hx
  have hR : RealizesOnBackwardRadii r T.toEquiv Φ ρ := realizes_cutoff_unstableRadii hδ hx hα₁ r hF
  have hΦ₀ : Φ 0 0 = x := by
    change C.chart (intOrbit T x 0) 0 = x
    simpa only [intOrbit, zpow_zero, Equiv.Perm.one_apply] using C.chart_zero x hx
  have hLip (k : ℕ) (p : Coord du ds) (hp : ‖p‖ < ρ k) :
      dist (Φ (-(k : ℤ)) 0) (Φ (-(k : ℤ)) p) ≤
        (C.rad x)⁻¹ * Real.exp (δ * k) * ‖p‖ :=
    unstableRadii_dist_le hδ hx k p (hp.trans_le
      (mul_le_of_le_one_left (unstableRadii_pos hx k).le hα₁))
  change range P = _
  apply Subset.antisymm
  · rintro _ ⟨u, rfl⟩
    obtain ⟨k, _, hk⟩ := exists_preIter_lt_radius_from hslow hr hρ u 0
    have hg := sub_pos.mpr hr
    refine ⟨(r.γ - δ) / 2, half_pos hg, ?_⟩
    filter_upwards [eventually_ge_atTop k,
      eventually_mul_exp_le (C := (C.rad x)⁻¹ * ‖u‖) hg] with i hi he
    have hDecay := dist_symm_iterate_leafParamOnRadii_le hslow hR hr.le hρ
      (inv_nonneg.mpr (C.rad_pos _ hx).le) hLip hk hi
    rw [hΦ₀] at hDecay
    exact hDecay.trans (by simpa only [neg_mul] using he)
  · intro y hy
    have hsmall : α * Real.exp (-δ) ≤ 1 :=
      (mul_le_of_le_one_right hα.le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hδ))).trans hα₁
    obtain ⟨k, hk⟩ := chart_coordinate_backward_growth_uniform_with_tail (I := I) C
      (Y := {y}) (mul_pos hα (Real.exp_pos (-δ))) hsmall hδ hc hγ hx
      ((hRate y hy).mono (fun n hn z hz => (mem_singleton_iff.mp hz).symm ▸ hn))
    obtain ⟨p, hp, hpSlow, hpEq, hTail⟩ := hk y (mem_singleton y)
    let z (i : ℕ) := C.bwd ((⇑T.symm)^[k] x) i p
    have hSys : p ∈ S.unstableSet r₀.γ (-(k : ℤ)) := by
      refine ⟨z, rfl, fun i => ?_, hpSlow⟩
      have hidx : -(k : ℤ) - (i : ℤ) - 1 = -((k + i + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [hidx, hF]
      · rw [intOrbit_neg_nat, show k + i + 1 = i + 1 + k by omega,
          Function.iterate_add_apply]
        exact (C.fext _).apply_symm_apply _
      · rw [intOrbit_neg_nat]
        simpa only [Nat.add_assoc] using (hTail (i + 1)).le.trans
          (mul_le_mul_of_nonneg_right
            (mul_le_of_le_one_right hα.le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hδ)))
            (C.rad_pos _ (C.symm_iterate_mem_reg hx (k + (i + 1)))).le)
    rw [unstableSet_eq_of_ordered_rates r₀ r hfast] at hSys
    rw [show range P = _ from range_leafParamOnRadii hslow hR hr hρ]
    have hp' : ‖p‖ < ρ k := by
      simpa only [ρ, unstableRadii, mul_assoc] using (mem_ball_zero_iff.mp hp)
    refine mem_iUnion.mpr ⟨k, _, ⟨p, ⟨hSys, hp'⟩, rfl⟩, ?_⟩
    change (⇑T)^[k] (C.chart (intOrbit T x (-(k : ℤ))) p) = y
    rw [intOrbit_neg_nat, hpEq]
    exact T.right_inv.iterate k y

variable [I.Boundaryless] [IsManifold I ∞ M] [CompactSpace M] [BorelSpace M]

theorem cutoff_affineCharts
    (hA : ∀ z ∈ C.reg, ∃ (c : M) (L : Coord du ds ≃L[ℝ] E), C.chart z = Charts.affineChart I c z L)
    (hx : x ∈ C.reg)
    (hδ : 0 ≤ δ) {α : ℝ} (hα : α ≤ 1) (k : ℕ) :
    ∃ (c z : M) (L : Coord du ds ≃L[ℝ] E),
      (fun p => C.chart (intOrbit T x (-(k : ℤ))) p) = ⇑(Charts.affineChart I c z L) ∧
        ball 0 (α * unstableRadii C x k) ⊆ (Charts.affineChart I c z L).source := by
  have hk := intOrbit_reg C hx (-(k : ℤ))
  obtain ⟨c, L, hEq⟩ := hA _ hk
  refine ⟨c, _, L, congrArg (fun φ : OpenPartialHomeomorph (Coord du ds) M => (⇑φ)) hEq, ?_⟩
  rw [← hEq, intOrbit_neg_nat]
  exact (ball_subset_ball ((mul_le_of_le_one_left (unstableRadii_pos hx k).le hα).trans
    (unstableRadii_le_rad hδ hx k))).trans
      (C.ball_subset_source _ (C.symm_iterate_mem_reg hx k))

set_option maxHeartbeats 900000 in
/-- Small affine plaques of a truncated system assemble into an injective
immersion of the global unstable set with quantitative local contraction. -/
theorem cutoff_leafParam_geometry (F : M ≃ₘ^1⟮I, I⟯ M)
    (C : LyapunovCharts F.toHomeomorph μ lam δ du ds)
    (hA : ∀ z ∈ C.reg, ∃ (c : M) (L : Coord du ds ≃L[ℝ] E), C.chart z = Charts.affineChart I c z L)
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) (1 / 2)) {x : M} (hx : x ∈ C.reg)
    (hlam : 0 < lam) (hδ : 0 ≤ δ) (hδsmall : δ < lam / 16)
    {S : DominatedSystem (Eu du) (Eu ds)} (r₀ r : S.Rate)
    (hγ₀ : r₀.γ = lam / 8) (hγ : r.γ = 3 * lam / 4)
    (hθ : S.theta < 1) (hC : ∀ n, ContDiff ℝ 1 (S.h n))
    (hF : ∀ k p, ‖p‖ ≤ α * C.rad (intOrbit F.toHomeomorph x k) → S.F k p = C.fext (intOrbit F.toHomeomorph x k) p)
    (hRate : ∀ y ∈ Pesin.globalUnstable F.toHomeomorph x, ∀ᶠ n : ℕ in atTop,
      dist ((⇑F.toHomeomorph.symm)^[n] x) ((⇑F.toHomeomorph.symm)^[n] y) ≤
        Real.exp (-(lam / 4 * n))) :
    let P := leafParamOnRadii r F.toEquiv (fun n => C.chart (intOrbit F.toHomeomorph x n))
      (fun n => α * unstableRadii C x n)
    P 0 = x ∧ range P = Pesin.globalUnstable F.toHomeomorph x ∧ Function.Injective P ∧
      (∀ u, Function.Injective (mfderiv 𝓘(ℝ, Eu du) I P u)) ∧
      (∀ u ∈ closedBall 0 (α * unstableRadii C x 0 / 2), C.rad x * ‖u‖ ≤ dist x (P u)) ∧
      ∀ u, ‖u‖ < α * unstableRadii C x 0 → ∀ i : ℕ,
        dist ((⇑F.toHomeomorph.symm)^[i] x) ((⇑F.toHomeomorph.symm)^[i] (P u)) ≤
          (C.rad x)⁻¹ * ‖u‖ * Real.exp (-(lam / 2 * i)) := by
  have hα₁ : α ≤ 1 := hα.2.le.trans (by norm_num)
  have hr : δ < r.γ := by rw [hγ]; linarith
  let Φ (n : ℤ) : Coord du ds → M := C.chart (intOrbit F.toHomeomorph x n)
  let ρ (n : ℕ) := α * unstableRadii C x n
  let P := leafParamOnRadii r F.toEquiv Φ ρ
  have hρ : 0 < ρ 0 := mul_pos hα.1 (unstableRadii_pos hx 0)
  have hslow := cutoff_unstableRadii_slow hα.1.le hx
  have hR : RealizesOnBackwardRadii r F.toEquiv Φ ρ := realizes_cutoff_unstableRadii hδ hx hα₁ r hF
  have hΦ := cutoff_affineCharts hA hx hδ hα₁
  have hΦ₀ : Φ 0 0 = x := by
    change C.chart (intOrbit F.toHomeomorph x 0) 0 = x
    simpa only [intOrbit, zpow_zero, Equiv.Perm.one_apply] using C.chart_zero x hx
  have himm := leafParamOnRadii_contMDiff_immersion r hC hθ F hslow hR hr hρ hΦ
  refine ⟨(leafParamOnRadii_zero hslow hR hr.le hρ).trans hΦ₀, ?_, ?_, himm.2, ?_, ?_⟩
  · exact range_leafParamOnCutoffRadii (I := I) hδ hx hα.1 hα₁ (by linarith) r₀ r
      (by rw [hγ₀]; linarith) (by rw [hγ₀, hγ]; linarith) hr hF hRate
  · apply leafParamOnRadii_injective hslow hR hr hρ
    intro n
    exact (C.chart _).injOn.mono ((ball_subset_ball
      ((mul_le_of_le_one_left (unstableRadii_pos hx n).le hα₁).trans (unstableRadii_le_rad hδ hx n))).trans
        (by rw [intOrbit_neg_nat]; exact C.ball_subset_source _ (C.symm_iterate_mem_reg hx n)))
  · intro u hu
    have hu' : ‖u‖ < ρ 0 := (mem_closedBall_zero_iff.mp hu).trans_lt (half_lt_self hρ)
    have he : P u = C.chart x (gpt r 0 u) := by
      change leafParamOnRadii r F.toEquiv Φ ρ u = _
      rw [leafParamOnRadii_eq_term hslow hR hr.le (k := 0) (by simpa using hu')]
      simp [term, Φ, intOrbit]
    have hu'' : gpt r 0 u ∈ ball (0 : Coord du ds) (C.rad x) := by
      rw [mem_ball_zero_iff, norm_gpt]
      exact hu'.trans_le ((mul_le_of_le_one_left (unstableRadii_pos hx 0).le hα₁).trans
        (unstableRadii_le_rad hδ hx 0))
    have h := C.dist_le_chart x hx 0 (mem_ball_self (C.rad_pos x hx)) _ hu''
    rw [dist_zero_left, norm_gpt, C.chart_zero x hx, ← he, ← div_eq_inv_mul] at h
    exact (mul_comm _ _).trans_le ((le_div_iff₀ (C.rad_pos x hx)).mp h)
  · intro u hu i
    have hInv : 0 ≤ (C.rad x)⁻¹ := inv_nonneg.mpr (C.rad_pos x hx).le
    have hLip (n : ℕ) (p : Coord du ds) (hp : ‖p‖ < ρ n) :
        dist (Φ (-(n : ℤ)) 0) (Φ (-(n : ℤ)) p) ≤ (C.rad x)⁻¹ * Real.exp (δ * n) * ‖p‖ :=
      unstableRadii_dist_le hδ hx n p (hp.trans_le (mul_le_of_le_one_left (unstableRadii_pos hx n).le hα₁))
    have h := dist_symm_iterate_leafParamOnRadii_le hslow hR hr.le hρ hInv hLip
      (k := 0) (by simpa using hu) (Nat.zero_le i)
    rw [hΦ₀] at h
    refine h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (mul_nonneg hInv (norm_nonneg _)))
    exact neg_le_neg (mul_le_mul_of_nonneg_right (by rw [hγ]; linarith) (Nat.cast_nonneg i))

set_option maxHeartbeats 1100000 in
set_option synthInstance.maxHeartbeats 140000 in
/-- The higher-order graph construction gives a genuine global immersed
unstable leaf, with the same radial and contraction estimates on a smaller plaque. -/
theorem exists_globalUnstable_of_higherAffineCharts {k : ℕ} (hk : 2 ≤ k)
    (F : M ≃ₘ^k⟮I, I⟯ M) (C : LyapunovCharts F.toHomeomorph μ lam δ du ds)
    (hA : ∀ z ∈ C.reg, ∃ (c : M) (L : Coord du ds ≃L[ℝ] E), C.chart z = Charts.affineChart I c z L)
    {α H : ℝ} (hα : α ∈ Ioo (0 : ℝ) (1 / 2)) (hH : 0 ≤ H)
    (hLoc : ∀ z ∈ C.reg, ∀ p ∈ closedBall (0 : Coord du ds) (2 * (α * C.rad z)),
      ContDiffAt ℝ k (fun v => C.fext z v - C.lin z v) p ∧
        ∀ j : ℕ, 2 ≤ j → j ≤ k →
          ‖iteratedFDeriv ℝ j (fun v => C.fext z v - C.lin z v) p‖ ≤ H * (C.rad z)⁻¹)
    {x : M} (hx : x ∈ C.reg) (hlam : 0 < lam) (hδ : 0 ≤ δ) (hδsmall : δ < lam / 16)
    (hTemp : ((k : ℝ) + 1) * δ < 3 * lam / 4)
    (hs : Real.exp δ + (1 + 2 * bumpC1 (Coord du ds)) * δ < Real.exp (lam / 8))
    (hu : Real.exp (lam / 8 - (lam - δ)) +
      (1 + 2 * bumpC1 (Coord du ds)) * δ * Real.exp (-(lam / 8)) < 1)
    (hgap : Real.exp δ + 3 * ((1 + 2 * bumpC1 (Coord du ds)) * δ) < Real.exp (lam - δ))
    (hfast : Real.exp (3 * lam / 4 - (lam - δ)) +
      (1 + 2 * bumpC1 (Coord du ds)) * δ * Real.exp (-(3 * lam / 4)) < 1)
    (hRate : ∀ y ∈ Pesin.globalUnstable F.toHomeomorph x, ∀ᶠ n : ℕ in atTop,
      dist ((⇑F.toHomeomorph.symm)^[n] x) ((⇑F.toHomeomorph.symm)^[n] y) ≤
        Real.exp (-(lam / 4 * n))) :
    ∃ P : Eu du → M,
      P 0 = x ∧ range P = Pesin.globalUnstable F.toHomeomorph x ∧ Function.Injective P ∧
      ContMDiff 𝓘(ℝ, Eu du) I k P ∧ (∀ u, Function.Injective (mfderiv 𝓘(ℝ, Eu du) I P u)) ∧
      (∀ u ∈ closedBall 0 (α * unstableRadii C x 0 / 2), C.rad x * ‖u‖ ≤ dist x (P u)) ∧
      ∀ u, ‖u‖ < α * unstableRadii C x 0 → ∀ i : ℕ,
        dist ((⇑F.toHomeomorph.symm)^[i] x) ((⇑F.toHomeomorph.symm)^[i] (P u)) ≤
          (C.rad x)⁻¹ * ‖u‖ * Real.exp (-(lam / 2 * i)) := by
  let F₁ : M ≃ₘ^1⟮I, I⟯ M := ⟨F.toEquiv, F.contMDiff.of_le (by exact_mod_cast (by omega : 1 ≤ k)),
    F.symm.contMDiff.of_le (by exact_mod_cast (by omega : 1 ≤ k))⟩
  have hα₁ : α ≤ 1 := hα.2.le.trans (by norm_num)
  obtain ⟨S, ha, hb, hSδ, hS, hF⟩ := exists_cutoff_dominatedSystem_along_orbit hx hα.1
  have hSδ' : (S.δ : ℝ) = (1 + 2 * bumpC1 (Coord du ds)) * δ := by
    rw [hSδ]
    push_cast
    rw [Real.coe_toNNReal _ hδ, coe_bumpC1nn]
  let r₀ : S.Rate := ⟨lam / 8, by rw [hb, hSδ']; exact hs, by rw [ha, hSδ']; exact hu⟩
  let r : S.Rate := ⟨3 * lam / 4,
    by rw [hb, hSδ']; exact hs.trans (Real.exp_lt_exp.mpr (by linarith)),
    by rw [ha, hSδ']; exact hfast⟩
  have hr : δ < r.γ := by dsimp [r]; linarith
  have hθ : S.theta < 1 := theta_lt_one r (by rw [ha, hb, hSδ']; exact hgap)
  have hTempered := higherCutoff_remainders_tempered hk hδ C hx hα hH hLoc
  simp only [← hS] at hTempered
  obtain ⟨hC, hD₀, hB⟩ := hTempered
  have hG (n : ℤ) : ContDiff ℝ k (graphMap r n) := by
    apply contDiff_graphMap_of_tempered_derivatives hk r n (by dsimp [r]; positivity) hTemp hC hD₀
    intro R _
    obtain ⟨K, hK, hKbound⟩ := hB n
    exact ⟨fun _ => K, fun _ => hK, fun j _ hj i p _ => hKbound j hj i p⟩
  let Φ (n : ℤ) : Coord du ds → M := C.chart (intOrbit F.toHomeomorph x n)
  let ρ (n : ℕ) := α * unstableRadii C x n
  let P := leafParamOnRadii r F.toEquiv Φ ρ
  have hρ : 0 < ρ 0 := mul_pos hα.1 (unstableRadii_pos hx 0)
  have hslow := cutoff_unstableRadii_slow hα.1.le hx
  have hR : RealizesOnBackwardRadii r F.toEquiv Φ ρ := realizes_cutoff_unstableRadii hδ hx hα₁ r hF
  have hΦ := cutoff_affineCharts hA hx hδ hα₁
  have hC₁ (n : ℤ) : ContDiff ℝ 1 (S.h n) := (hC n).of_le (by exact_mod_cast (by omega : 1 ≤ k))
  obtain ⟨h0, hRange, hInj, hImm, hLow, hExp⟩ :=
    cutoff_leafParam_geometry F₁ C hA hα hx hlam hδ hδsmall r₀ r rfl rfl hθ hC₁ hF hRate
  exact ⟨P, h0, hRange, hInj,
    leafParamOnRadii_contMDiff_of_contDiff_graph (by omega) r hC hG F hslow hR hr hρ hΦ,
    hImm, hLow, hExp⟩

end RenormalisationCLT.Pesin.Maldonado
