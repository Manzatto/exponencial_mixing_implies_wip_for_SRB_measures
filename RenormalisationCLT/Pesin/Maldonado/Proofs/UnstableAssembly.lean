import RenormalisationCLT.Pesin.Maldonado.Proofs.GlobalUnstableRate
import RenormalisationCLT.Pesin.Maldonado.Proofs.ChartConstruction
import RenormalisationCLT.Pesin.Unstable.LeafParamHolder
import RenormalisationCLT.Pesin.Unstable.LeafPathLift
import RenormalisationCLT.Pesin.Regularity.TemperedUnstableHolder

/-! Assembly of the global unstable set in a family of Lyapunov charts. -/

open Set Filter Topology Metric MeasureTheory Bundle
open scoped ContDiff Manifold

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado

open PesinCore PesinCore.DominatedSystem PesinUnstable

variable {M : Type*} [MetricSpace M] [MeasurableSpace M]
  {T : M ≃ₜ M} {μ : Measure M} {lam δ : ℝ} {du ds : ℕ}
  (C : LyapunovCharts T μ lam δ du ds)

private theorem orbit_zero (x : M) : intOrbit T x 0 = x := by simp [intOrbit]

private theorem orbit_neg (x : M) (k : ℕ) :
    intOrbit T x (-(k : ℤ)) = (⇑T.symm)^[k] x := by
  simp [intOrbit, ← inv_pow, Equiv.Perm.coe_pow]

private theorem backward_step (x : M) (k : ℕ) :
    T ((⇑T.symm)^[k + 1] x) = (⇑T.symm)^[k] x := by
  rw [Function.iterate_succ_apply', T.apply_symm_apply]

private theorem orbit_pred (x : M) (n : ℤ) :
    T (intOrbit T x (n - 1)) = intOrbit T x n := by
  calc
    _ = (((T.toEquiv : Equiv.Perm M) ^ (1 : ℤ)) * (T.toEquiv ^ (n - 1))) x := by
      rw [zpow_one, Equiv.Perm.mul_apply]
      rfl
    _ = _ := by rw [← zpow_add, show 1 + (n - 1) = n by omega]; rfl

private theorem orbit_reg {x : M} (hx : x ∈ C.reg) (n : ℤ) : intOrbit T x n ∈ C.reg := by
  cases n with
  | ofNat k =>
    change intOrbit T x (k : ℤ) ∈ C.reg
    have he : intOrbit T x (k : ℤ) = (⇑T)^[k] x := by
      simp [intOrbit, Equiv.Perm.coe_pow]
    rw [he]
    clear he
    induction k with
    | zero => exact hx
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact (C.apply_mem_reg_iff _).mpr ih
  | negSucc k =>
    change intOrbit T x (-((k + 1 : ℕ) : ℤ)) ∈ C.reg
    rw [orbit_neg]
    exact C.symm_iterate_mem_reg hx _

variable {C}

/-- The global cut-off backward orbit in charts is the unique backward
orbit of the dominated system, including at any negative starting time. -/
theorem chartUnstableAtRate_eq_system (x : M)
    {S : DominatedSystem (Eu du) (Eu ds)}
    (hF : ∀ k, S.F k = (C.fext (intOrbit T x k) : Coord du ds → Coord du ds))
    (k : ℕ) (γ : ℝ) :
    C.chartUnstableAtRate ((⇑T.symm)^[k] x) γ = S.unstableSet γ (-(k : ℤ)) := by
  let xk := (⇑T.symm)^[k] x
  have hStep (n : ℕ) : S.F (-(k : ℤ) - (n : ℤ) - 1) =
      (C.fext ((⇑T.symm)^[n + 1] xk) : Coord du ds → Coord du ds) := by
    rw [hF, show -(k : ℤ) - (n : ℤ) - 1 = -((n + 1 + k : ℕ) : ℤ) by push_cast; ring,
      orbit_neg, Function.iterate_add_apply]
  have hOrbit (p : Coord du ds) : S.IsBackwardOrbit (-(k : ℤ)) (fun n => C.bwd xk n p) := by
    intro n
    rw [hStep]
    exact (C.fext _).apply_symm_apply _
  ext p
  change GrowthBounded γ (fun n => C.bwd xk n p) ↔
    ∃ z : ℕ → Coord du ds, z 0 = p ∧ S.IsBackwardOrbit (-(k : ℤ)) z ∧ GrowthBounded γ z
  refine ⟨fun h => ⟨_, rfl, hOrbit p, h⟩, ?_⟩
  rintro ⟨z, h0, hz, h⟩
  have hUnique (n : ℕ) : z n = C.bwd xk n p := by
    induction n with
    | zero => exact h0
    | succ n ih =>
      have he := hz n
      rw [hStep, ih] at he
      exact (C.fext _).injective (he.trans ((C.fext _).apply_symm_apply _).symm)
  simpa only [← hUnique] using h

variable (C) (x : M)

/-- The radii in the backwards Lyapunov charts give the open local plaques. -/
def unstableRadii (k : ℕ) : ℝ := Real.exp (-δ) * C.rad ((⇑T.symm)^[k] x)

variable {C x}

theorem unstableRadii_slow (hx : x ∈ C.reg) (k : ℕ) :
    Real.exp (-δ) * unstableRadii C x k ≤ unstableRadii C x (k + 1) := by
  unfold unstableRadii
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  have h := C.rad_apply_le _ (C.symm_iterate_mem_reg hx (k + 1))
  rw [backward_step] at h
  have hh := mul_le_mul_of_nonneg_left h (Real.exp_pos (-δ)).le
  rwa [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at hh

theorem unstableRadii_pos (hx : x ∈ C.reg) (k : ℕ) : 0 < unstableRadii C x k :=
  mul_pos (Real.exp_pos _) (C.rad_pos _ (C.symm_iterate_mem_reg hx k))

theorem unstableRadii_le_rad (hδ : 0 ≤ δ) (hx : x ∈ C.reg) (k : ℕ) :
    unstableRadii C x k ≤ C.rad ((⇑T.symm)^[k] x) :=
  mul_le_of_le_one_left (C.rad_pos _ (C.symm_iterate_mem_reg hx k)).le
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hδ))

theorem realizes_unstableRadii (hδ : 0 ≤ δ) (hx : x ∈ C.reg)
    {S : DominatedSystem (Eu du) (Eu ds)} (r : S.Rate)
    (hF : ∀ k, S.F k = (C.fext (intOrbit T x k) : Coord du ds → Coord du ds)) :
    RealizesOnBackwardRadii r T.toEquiv (fun k => C.chart (intOrbit T x k)) (unstableRadii C x) := by
  intro k p hp
  dsimp only
  rw [hF, show -((k : ℤ) + 1) = -((k + 1 : ℕ) : ℤ) by push_cast; ring, orbit_neg, orbit_neg]
  have hp' : p ∈ ball (0 : Coord du ds) (C.rad ((⇑T.symm)^[k + 1] x)) :=
    mem_ball_zero_iff.mpr (hp.trans_le (unstableRadii_le_rad hδ hx (k + 1)))
  have h := (C.chart_fext _ (C.symm_iterate_mem_reg hx (k + 1)) p hp').2
  rw [backward_step] at h
  exact h.symm

/-- The ambient metric distortion at the backward base points is tempered. -/
theorem unstableRadii_dist_le (hδ : 0 ≤ δ) (hx : x ∈ C.reg) (k : ℕ) (p : Coord du ds)
    (hp : ‖p‖ < unstableRadii C x k) :
    dist (C.chart (intOrbit T x (-(k : ℤ))) 0) (C.chart (intOrbit T x (-(k : ℤ))) p) ≤
      (C.rad x)⁻¹ * Real.exp (δ * k) * ‖p‖ := by
  rw [orbit_neg]
  let xk := (⇑T.symm)^[k] x
  have hxk : xk ∈ C.reg := C.symm_iterate_mem_reg hx k
  have hp' : p ∈ ball (0 : Coord du ds) (C.rad xk) :=
    mem_ball_zero_iff.mpr (hp.trans_le (unstableRadii_le_rad hδ hx k))
  have h := C.dist_chart_le xk hxk 0 (mem_ball_self (C.rad_pos _ hxk)) p hp'
  rw [dist_zero_left] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  calc
    _ ≤ (Real.exp (-δ * k) * C.rad x)⁻¹ :=
      inv_anti₀ (mul_pos (Real.exp_pos _) (C.rad_pos _ hx)) (C.rad_symm_iterate_lower hx k)
    _ = _ := by rw [mul_inv, ← Real.exp_neg, neg_mul, neg_neg, mul_comm]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]

set_option maxHeartbeats 900000 in
set_option synthInstance.maxHeartbeats 100000 in
/-- The global unstable leaf is the union of the backward plaques, with
an injective immersion at the full Hölder exponent and quantitative
metric bounds on the time-zero plaque. Backward contraction is locally
uniform in the leaf parameters. -/
theorem exists_globalUnstable_of_affineCharts_locallyUniform
    {β : ℝ} (F : Pesin.C1PlusHolderDiffeo I M β)
    (C : LyapunovCharts F.toHomeomorph μ lam δ du ds) (hAffine : HasAffineCharts (I := I) C)
    (hFull : HasFullHolderCharts C.toLocalLyapunovCharts β)
    {x : M} (hx : x ∈ C.reg) (hlam : 0 < lam) (hδ : 0 ≤ δ) (hδsmall : δ < lam / 16)
    (hs : Real.exp δ + δ < Real.exp (lam / 8))
    (hu : Real.exp (lam / 8 - (lam - δ)) + δ * Real.exp (-(lam / 8)) < 1)
    (hgap : Real.exp δ + 3 * δ < Real.exp (lam - δ))
    (hbunch : Real.exp δ * (Real.exp δ + 2 * δ) < Real.exp (lam - δ) - δ)
    (hfast : Real.exp (3 * lam / 4 - (lam - δ)) + δ * Real.exp (-(3 * lam / 4)) < 1)
    (hRate : ∀ y ∈ Pesin.globalUnstable F.toHomeomorph x, ∀ᶠ n : ℕ in atTop,
      dist ((⇑F.toHomeomorph.symm)^[n] x) ((⇑F.toHomeomorph.symm)^[n] y) ≤
        Real.exp (-(lam / 4 * n))) :
    ∃ P : Eu du → M, P 0 = x ∧ range P = Pesin.globalUnstable F.toHomeomorph x ∧
      Function.Injective P ∧ Pesin.IsC1PlusHolder 𝓘(ℝ, Eu du) I β P ∧
      (∀ u, Function.Injective (mfderiv 𝓘(ℝ, Eu du) I P u)) ∧
      UniformUnstablePathLift I F.toHomeomorph x (lam / 4) P ∧
      (∀ u ∈ closedBall 0 (unstableRadii C x 0 / 2), C.rad x * ‖u‖ ≤ dist x (P u)) ∧
      (∀ u, ‖u‖ < unstableRadii C x 0 → ∀ i : ℕ,
        dist ((⇑F.toHomeomorph.symm)^[i] x) ((⇑F.toHomeomorph.symm)^[i] (P u)) ≤
          (C.rad x)⁻¹ * ‖u‖ * Real.exp (-(lam / 2 * i))) ∧
      (∀ u, ∃ U ∈ 𝓝 u, ∃ K : ℝ, ∀ᶠ n : ℕ in atTop, ∀ v ∈ U,
        dist ((⇑F.toHomeomorph.symm)^[n] (P v)) ((⇑F.toHomeomorph.symm)^[n] (P u)) ≤
          K * Real.exp (-((3 * lam / 4 - δ) * n))) ∧
      (∀ u, ∃ K ≥ 0, ∀ᶠ n : ℕ in atTop,
        dist ((⇑F.toHomeomorph.symm)^[n] (P u)) ((⇑F.toHomeomorph.symm)^[n] x) ≤
          K * Real.exp (-((3 * lam / 4 - δ) * n))) := by
  let T := F.toHomeomorph
  obtain ⟨S, ha, hb, hδS, hF, hS⟩ := exists_dominatedSystem_along_orbit C hx
  have hδ' : (S.δ : ℝ) = δ := by rw [hδS, Real.coe_toNNReal _ hδ]
  let r : S.Rate :=
    { γ := 3 * lam / 4
      stable := by
        rw [hb, hδ']
        exact hs.trans (Real.exp_lt_exp.mpr (by linarith))
      unstable := by rw [ha, hδ']; exact hfast }
  have hθ : S.theta < 1 := theta_lt_one r (by rw [ha, hb, hδ']; exact hgap)
  have hr : δ < r.γ := by dsimp [r]; linarith
  have hC (k : ℤ) : ContDiff ℝ 1 (S.h k) := by
    rw [show S.h k = _ from funext (hS k)]
    exact (C.contDiff_fext _).sub (C.lin _).contDiff
  let Φ (k : ℤ) : Coord du ds → M := C.chart (intOrbit T x k)
  let ρ := unstableRadii C x
  have hρ : 0 < ρ 0 := unstableRadii_pos hx 0
  have hslow := unstableRadii_slow hx
  have hR := realizes_unstableRadii hδ hx r hF
  have hΦ (k : ℕ) : ∃ (c z : M) (L : Coord du ds ≃L[ℝ] E),
      Φ (-(k : ℤ)) = Charts.affineChart I c z L ∧ ball 0 (ρ k) ⊆ (Charts.affineChart I c z L).source := by
    have hk : intOrbit T x (-(k : ℤ)) ∈ C.reg := by
      rw [orbit_neg]
      exact C.symm_iterate_mem_reg hx k
    obtain ⟨c, L, he⟩ := hAffine _ hk
    refine ⟨c, _, L, congrArg (fun φ : OpenPartialHomeomorph (Coord du ds) M => (⇑φ)) he, ?_⟩
    rw [← he, orbit_neg]
    apply (ball_subset_ball (unstableRadii_le_rad hδ hx k)).trans
    exact C.ball_subset_source _ (C.symm_iterate_mem_reg hx k)
  have hInj (k : ℕ) : InjOn (Φ (-(k : ℤ))) (ball 0 (ρ k)) := by
    change InjOn (⇑(C.chart (intOrbit T x (-(k : ℤ))))) _
    rw [orbit_neg]
    exact (C.chart _).injOn.mono ((ball_subset_ball (unstableRadii_le_rad hδ hx k)).trans
      (C.ball_subset_source _ (C.symm_iterate_mem_reg hx k)))
  let P := leafParamOnRadii r T.toEquiv Φ ρ
  have hφ0 : Φ 0 0 = x := by
    change C.chart (intOrbit T x 0) 0 = x
    rw [orbit_zero, C.chart_zero _ hx]
  have hzero : P 0 = x := (leafParamOnRadii_zero hslow hR hr.le hρ).trans hφ0
  have hLip := unstableRadii_dist_le hδ hx
  have hInvRad : 0 ≤ (C.rad x)⁻¹ := inv_nonneg.mpr (C.rad_pos x hx).le
  have hDecay {u : Eu du} {k i : ℕ} (hk : ‖preIter r k u‖ < ρ k) (hki : k ≤ i) :
      dist ((⇑T.symm)^[i] x) ((⇑T.symm)^[i] (P u)) ≤
        (C.rad x)⁻¹ * ‖u‖ * Real.exp (-((r.γ - δ) * i)) := by
    have hh : dist ((⇑T.symm)^[i] (Φ 0 0)) ((⇑T.symm)^[i] (P u)) ≤
        (C.rad x)⁻¹ * ‖u‖ * Real.exp (-((r.γ - δ) * i)) :=
      dist_symm_iterate_leafParamOnRadii_le hslow hR hr.le hρ hInvRad hLip hk hki
    rwa [hφ0] at hh
  have hRange : range P = Pesin.globalUnstable T x := by
    apply Subset.antisymm
    · rintro _ ⟨u, rfl⟩
      obtain ⟨k, _, hk⟩ := exists_preIter_lt_radius_from hslow hr hρ u 0
      have hg : 0 < r.γ - δ := sub_pos.mpr hr
      refine ⟨(r.γ - δ) / 2, half_pos hg, ?_⟩
      filter_upwards [eventually_ge_atTop k,
        eventually_mul_exp_le (C := (C.rad x)⁻¹ * ‖u‖) hg] with i hi he
      exact (hDecay hk hi).trans (by simpa only [neg_mul] using he)
    · intro y hy
      obtain ⟨k, p, hp, huRate, hpEq⟩ := chart_coordinate_backward_growth (I := I) C (c := lam / 4)
        (γ := lam / 8) (Real.exp_pos (-δ)) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hδ))
        hδ (by linarith) (by linarith) hx (hRate y hy)
      have hrA : Real.exp r.γ ≤ Real.exp (lam - δ) - δ := by
        simpa only [r, DominatedSystem.lam, ha, hδ'] using exp_le_lam r
      have hpFast := chartUnstableAtRate_subset_of_admissible C
        (C.symm_iterate_mem_reg hx k) hδ hs hu hgap hrA huRate
      have hpSys := hpFast
      rw [chartUnstableAtRate_eq_system x hF] at hpSys
      rw [show range P = _ from range_leafParamOnRadii hslow hR hr hρ]
      refine mem_iUnion.mpr ⟨k, _, ⟨p, ⟨hpSys, mem_ball_zero_iff.mp hp⟩, rfl⟩, ?_⟩
      change (⇑T)^[k] (C.chart (intOrbit T x (-(k : ℤ))) p) = y
      rw [orbit_neg, hpEq]
      exact T.right_inv.iterate k y
  have hImm := leafParamOnRadii_contMDiff_immersion r hC hθ F.toDiffeomorph hslow hR hr hρ hΦ
  have hHolder : Pesin.IsC1PlusHolder 𝓘(ℝ, Eu du) I β P := by
    obtain ⟨B, hB, hBound⟩ := hFull
    let A (n : ℤ) := B * (C.rad (intOrbit T x n))⁻¹
    have hreg (n : ℤ) : intOrbit T x n ∈ C.reg := orbit_reg C hx n
    have hA (n : ℤ) : 0 ≤ A n := mul_nonneg hB (inv_nonneg.mpr (C.rad_pos _ (hreg n)).le)
    have hAstep (n : ℤ) : A (n - 1) ≤ Real.exp δ * A n := by
      have h := C.rad_apply_le _ (hreg (n - 1))
      rw [orbit_pred] at h
      have h₁ : Real.exp (-δ) * C.rad (intOrbit T x n) ≤ C.rad (intOrbit T x (n - 1)) := by
        have hh := mul_le_mul_of_nonneg_left h (Real.exp_pos (-δ)).le
        rwa [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at hh
      have hInv := inv_anti₀ (mul_pos (Real.exp_pos _) (C.rad_pos _ (hreg n))) h₁
      rw [mul_inv, ← Real.exp_neg, neg_neg] at hInv
      change B * (C.rad (intOrbit T x (n - 1)))⁻¹ ≤ Real.exp δ * (B * (C.rad (intOrbit T x n))⁻¹)
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left hInv hB
    have hDerF (n : ℤ) (p q : Coord du ds) :
        ‖fderiv ℝ (S.F n) p - fderiv ℝ (S.F n) q‖ ≤ A n * ‖p - q‖ ^ β := by
      rw [hF]
      exact hBound _ (hreg n) p q
    have hDerh (n : ℤ) (p q : Coord du ds) :
        ‖fderiv ℝ (S.h n) p - fderiv ℝ (S.h n) q‖ ≤ A n * ‖p - q‖ ^ β := by
      have he (v : Coord du ds) :
          fderiv ℝ (S.h n) v = fderiv ℝ (S.F n) v - C.lin (intOrbit T x n) := by
        rw [show S.h n = _ from funext (hS n), hF]
        exact (((C.contDiff_fext _).differentiable one_ne_zero v).hasFDerivAt.sub
          (C.lin _).hasFDerivAt).fderiv
      rw [he p, he q, sub_sub_sub_cancel_right]
      exact hDerF n p q
    have hLam : 1 ≤ S.lam := (Real.one_le_exp (by dsimp [r]; linarith : 0 ≤ r.γ)).trans (exp_le_lam r)
    have hb : Real.exp δ * S.theta < S.lam ^ β := by
      refine lt_of_lt_of_le ?_ (Real.one_le_rpow hLam F.β_pos.le)
      rw [DominatedSystem.theta, hb, hδ', ← mul_div_assoc]
      apply (div_lt_one (show 0 < S.lam from r.pos)).mpr
      simpa only [DominatedSystem.lam, ha, hδ'] using hbunch
    have hG (n : ℤ) (u : Eu du) : Charts.LocHolderAt (fderiv ℝ (graphMap r n)) β u := by
      refine ⟨2 * Real.exp δ / (S.lam * (S.lam ^ β - Real.exp δ * S.theta)) * A n,
        ?_, univ, univ_mem, fun p _ q _ => ?_⟩
      · exact mul_nonneg (by have := r.pos; have := sub_pos.mpr hb; positivity) (hA n)
      · exact holder_fderiv_graphMap_of_tempered r
          (fun j => (hC j).differentiable one_ne_zero) hθ hA F.β_pos.le
          (Real.exp_pos _).le hAstep hDerh hb n p q
    exact leafParamOnRadii_isC1PlusHolder r hC hθ F
      (fun n _ => ⟨A n, hA n, univ, univ_mem, fun p _ q _ => hDerF n p q⟩)
      hG hslow hR hr hρ hΦ
  refine ⟨P, hzero, hRange, leafParamOnRadii_injective hslow hR hr hρ hInj, hHolder, hImm.2,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro a b γ hγ hUniform
    obtain ⟨k, hk⟩ := chart_coordinate_backward_growth_uniform (I := I) C
      (Y := γ '' Icc a b) (c := lam / 4) (γ := lam / 8)
      (Real.exp_pos (-δ)) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hδ))
      hδ (by linarith) (by linarith) hx (hUniform.mono (fun n hn y hy => by
        obtain ⟨t, ht, rfl⟩ := hy
        exact hn t ht))
    obtain ⟨cc, z, L, hEq, hSource⟩ := hΦ k
    apply exists_pathLift_of_single_plaque r hC hθ F.toDiffeomorph hslow hR hr.le hγ k hEq hSource
    intro t ht
    obtain ⟨p, hp, hpU, hpEq⟩ := hk (γ t) (mem_image_of_mem γ ht)
    have hrA : Real.exp r.γ ≤ Real.exp (lam - δ) - δ := by
      simpa only [r, DominatedSystem.lam, ha, hδ'] using exp_le_lam r
    have hpFast := chartUnstableAtRate_subset_of_admissible C
      (C.symm_iterate_mem_reg hx k) hδ hs hu hgap hrA hpU
    rw [chartUnstableAtRate_eq_system x hF] at hpFast
    refine ⟨p, hp, hpFast, ?_⟩
    change C.chart (intOrbit T x (-(k : ℤ))) p = _
    rwa [orbit_neg]
  · intro u hu₀
    have hu : ‖u‖ < ρ 0 := (mem_closedBall_zero_iff.mp hu₀).trans_lt (half_lt_self hρ)
    have he : P u = C.chart x (gpt r 0 u) := by
      change leafParamOnRadii r T.toEquiv Φ ρ u = _
      rw [leafParamOnRadii_eq_term hslow hR hr.le (k := 0) (by simpa using hu)]
      simp [term, orbit_zero]
    have hu' : gpt r 0 u ∈ ball (0 : Coord du ds) (C.rad x) := by
      rw [mem_ball_zero_iff, norm_gpt]
      exact hu.trans_le (unstableRadii_le_rad hδ hx 0)
    have hh := C.dist_le_chart x hx 0 (mem_ball_self (C.rad_pos x hx)) _ hu'
    rw [dist_zero_left, norm_gpt, C.chart_zero x hx, ← he, ← div_eq_inv_mul] at hh
    exact (mul_comm _ _).trans_le ((le_div_iff₀ (C.rad_pos x hx)).mp hh)
  · intro u hu₀ i
    refine (hDecay (k := 0) (by simpa using hu₀) (Nat.zero_le i)).trans ?_
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg hInvRad (norm_nonneg _))
    apply Real.exp_le_exp.mpr
    have hγ : lam / 2 ≤ r.γ - δ := by dsimp [r]; linarith
    exact neg_le_neg (mul_le_mul_of_nonneg_right hγ (Nat.cast_nonneg i))

  · intro u
    obtain ⟨k, _, hk⟩ := exists_preIter_lt_radius_from hslow hr hρ u 0
    let U : Set (Eu du) := {v | ‖preIter r k v‖ < ρ k ∧ ‖v‖ < ‖u‖ + 1}
    have hU : U ∈ 𝓝 u :=
      ((continuous_preIter r k).norm.continuousAt.eventually_lt_const hk).and
        (continuous_norm.continuousAt.eventually_lt_const (lt_add_one ‖u‖))
    refine ⟨U, hU, (C.rad x)⁻¹ * (‖u‖ + 1 + ‖u‖), eventually_atTop.mpr ⟨k, ?_⟩⟩
    intro n hn v hv
    have hv' : ‖preIter r k v‖ < ρ k ∧ ‖v‖ < ‖u‖ + 1 := hv
    calc
      dist ((⇑T.symm)^[n] (P v)) ((⇑T.symm)^[n] (P u)) ≤
          dist ((⇑T.symm)^[n] (P v)) ((⇑T.symm)^[n] x) +
          dist ((⇑T.symm)^[n] x) ((⇑T.symm)^[n] (P u)) := dist_triangle _ _ _
      _ ≤ (C.rad x)⁻¹ * ‖v‖ * Real.exp (-((r.γ - δ) * n)) +
          (C.rad x)⁻¹ * ‖u‖ * Real.exp (-((r.γ - δ) * n)) := by
        rw [dist_comm ((⇑T.symm)^[n] (P v))]
        exact add_le_add (hDecay hv'.1 hn) (hDecay hk hn)
      _ = (C.rad x)⁻¹ * (‖v‖ + ‖u‖) * Real.exp (-((r.γ - δ) * n)) := by ring
      _ ≤ (C.rad x)⁻¹ * (‖u‖ + 1 + ‖u‖) * Real.exp (-((3 * lam / 4 - δ) * n)) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (add_le_add_left hv'.2.le _) hInvRad) (Real.exp_pos _).le
  · intro u
    obtain ⟨k, _, hk⟩ := exists_preIter_lt_radius_from hslow hr hρ u 0
    refine ⟨(C.rad x)⁻¹ * ‖u‖, mul_nonneg hInvRad (norm_nonneg _), eventually_atTop.mpr ⟨k, ?_⟩⟩
    intro n hn
    change dist ((⇑T.symm)^[n] (P u)) ((⇑T.symm)^[n] x) ≤
      (C.rad x)⁻¹ * ‖u‖ * Real.exp (-((r.γ - δ) * n))
    rw [dist_comm]
    exact hDecay hk hn

/-- An assembled global unstable leaf with its bounds on the time-zero plaque. -/
theorem exists_globalUnstable_of_affineCharts
    {β : ℝ} (F : Pesin.C1PlusHolderDiffeo I M β)
    (C : LyapunovCharts F.toHomeomorph μ lam δ du ds) (hAffine : HasAffineCharts (I := I) C)
    (hFull : HasFullHolderCharts C.toLocalLyapunovCharts β)
    {x : M} (hx : x ∈ C.reg) (hlam : 0 < lam) (hδ : 0 ≤ δ) (hδsmall : δ < lam / 16)
    (hs : Real.exp δ + δ < Real.exp (lam / 8))
    (hu : Real.exp (lam / 8 - (lam - δ)) + δ * Real.exp (-(lam / 8)) < 1)
    (hgap : Real.exp δ + 3 * δ < Real.exp (lam - δ))
    (hbunch : Real.exp δ * (Real.exp δ + 2 * δ) < Real.exp (lam - δ) - δ)
    (hfast : Real.exp (3 * lam / 4 - (lam - δ)) + δ * Real.exp (-(3 * lam / 4)) < 1)
    (hRate : ∀ y ∈ Pesin.globalUnstable F.toHomeomorph x, ∀ᶠ n : ℕ in atTop,
      dist ((⇑F.toHomeomorph.symm)^[n] x) ((⇑F.toHomeomorph.symm)^[n] y) ≤
        Real.exp (-(lam / 4 * n))) :
    ∃ P : Eu du → M, P 0 = x ∧ range P = Pesin.globalUnstable F.toHomeomorph x ∧
      Function.Injective P ∧ Pesin.IsC1PlusHolder 𝓘(ℝ, Eu du) I β P ∧
      (∀ u, Function.Injective (mfderiv 𝓘(ℝ, Eu du) I P u)) ∧
      UniformUnstablePathLift I F.toHomeomorph x (lam / 4) P ∧
      (∀ u ∈ closedBall 0 (unstableRadii C x 0 / 2), C.rad x * ‖u‖ ≤ dist x (P u)) ∧
      (∀ u, ‖u‖ < unstableRadii C x 0 → ∀ i : ℕ,
        dist ((⇑F.toHomeomorph.symm)^[i] x) ((⇑F.toHomeomorph.symm)^[i] (P u)) ≤
          (C.rad x)⁻¹ * ‖u‖ * Real.exp (-(lam / 2 * i))) := by
  obtain ⟨P, hZero, hRange, hInj, hHolder, hImm, hLift, hNorm, hDecay, _⟩ :=
    exists_globalUnstable_of_affineCharts_locallyUniform F C hAffine hFull hx
      hlam hδ hδsmall hs hu hgap hbunch hfast hRate
  exact ⟨P, hZero, hRange, hInj, hHolder, hImm, hLift, hNorm, hDecay⟩

end RenormalisationCLT.Pesin.Maldonado
