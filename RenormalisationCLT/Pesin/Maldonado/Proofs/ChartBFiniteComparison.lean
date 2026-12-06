import RenormalisationCLT.Pesin.Maldonado.Proofs.ChartBOrbitTracking

/-! Quantitative comparison on a finite backward segment for the unstable
tangent graph and a nearby orbit's parametrized tangent vector. -/

open Set Filter Metric MeasureTheory Topology Bundle
open scoped NNReal ContDiff Manifold

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [MeasurableSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [hRiem : IsRiemannianManifold I M]
  {T : M ≃ₜ M} {μ : Measure M} {lam δ : ℝ} {du ds : ℕ}
  (C : LyapunovCharts T μ lam δ du ds)

include hRiem in
set_option maxHeartbeats 900000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Compare the tangent vectors in the first chart of a finite backward
segment. The term depending on the initial distance comes from tracking the
perturbed orbit. The other term bounds the unobserved backward tail. -/
theorem norm_residual_of_finite_chart_tracking {τ γ : ℝ}
    (hτ : 0 < τ) (hδ : 0 ≤ δ) (hγ : 2 * δ ≤ γ)
    {G : ℝ≥0} (hG : 1 ≤ G) (hLip : LipschitzWith G T.symm)
    (η : M → Eu du → Eu ds)
    (hη : ∀ x ∈ C.reg, C.chartUnstable x = {p | p.2 = η x p.1} ∧ η x 0 = 0 ∧
      ContDiff ℝ 1 (η x) ∧ LipschitzWith 1 (η x))
    (hBack : ∀ x ∈ C.reg, ∀ p ∈ C.chartUnstable x, ∀ q ∈ C.chartUnstable x, ∀ i : ℕ,
      ‖C.bwd x i p - C.bwd x i q‖ ≤ Real.exp (-γ * i) * ‖p - q‖)
    (hSmooth : ∀ x ∈ C.reg, ∀ y ∈ C.reg,
      ContDiffOn ℝ 1 ((C.chart x).symm ∘ C.chart y)
        ((C.chart y).source ∩ (C.chart y) ⁻¹' (C.chart x).target))
    {x y : M} (hx : x ∈ C.pesinSet τ) (hy : y ∈ C.pesinSet τ)
    {p : Coord du ds} (hp : p ∈ C.chartUnstable x) (hpSmall : ‖p‖ ≤ 5 * τ / 7)
    {f : Eu du → Coord du ds} (hf : ContDiff ℝ 1 f) (hfLip : LipschitzWith 2 f)
    (hfGraph : ∀ u, f u ∈ C.chartUnstable y)
    {a : Eu du} (haSmall : ‖f a‖ ≤ 5 * τ / 7)
    {N : ℕ} (hNear : 4 * τ⁻¹ ^ 2 * ((G : ℝ) * Real.exp (2 * δ)) ^ N *
        dist (C.chart x p) (C.chart y (f a)) < 1) :
    let d := dist (C.chart x p) (C.chart y (f a))
    let k := Real.exp δ + 2 * δ
    let q := Real.exp (-(γ - 2 * δ))
    let B := ((G : ℝ) * Real.exp δ) ^ C.α₂
    let R := fderiv ℝ ((C.chart x).symm ∘ C.chart y ∘ f) a
    ((C.chart x).symm (C.chart y (f a)) ∈ ball 0 (C.rad x) ∧
      C.chart x ((C.chart x).symm (C.chart y (f a))) = C.chart y (f a)) ∧
    ∀ u : Eu du,
      ‖slopeResidual (fderiv ℝ (η x) p.1) (R u)‖ ≤
        (2 * (2 * τ⁻¹ ^ 2) * (k * q) ^ N +
          2 * (δ * (τ⁻¹ ^ C.α₂) * B) * (2 * τ⁻¹ ^ 2) * ((k + 1) * B) ^ N * d ^ C.α₂) * ‖u‖ := by
  dsimp only
  let X (i : ℕ) := (⇑T.symm)^[i] x
  let Y (i : ℕ) := (⇑T.symm)^[i] y
  let P (i : ℕ) := C.bwd x i p
  let F (i : ℕ) := C.bwd y i ∘ f
  let V (i : ℕ) := (C.chart (X i)).symm ∘ C.chart (Y i) ∘ F i
  let Q (i : ℕ) := V i a
  let L (i : ℕ) := fderiv ℝ (η (X i)) (P i).1
  let A (i : ℕ) := C.lin (X (i + 1))
  let D (i : ℕ) := fderiv ℝ (C.fext (X (i + 1))) (P (i + 1))
  let D' (i : ℕ) := fderiv ℝ (C.fext (X (i + 1))) (Q (i + 1))
  let d := dist (C.chart x p) (C.chart y (f a))
  let q := Real.exp (-(γ - 2 * δ))
  let B := ((G : ℝ) * Real.exp δ) ^ C.α₂
  have hXR (i : ℕ) : X i ∈ C.reg := C.symm_iterate_mem_reg hx.1 i
  have hYR (i : ℕ) : Y i ∈ C.reg := C.symm_iterate_mem_reg hy.1 i
  have hdecay (z : M) (hz : z ∈ C.reg) (r : Coord du ds) (hr : r ∈ C.chartUnstable z) (i : ℕ) :
      ‖C.bwd z i r‖ ≤ ‖r‖ * Real.exp (-γ * i) := by
    have h₀ : (0 : Coord du ds) ∈ C.chartUnstable z := by
      rw [(hη z hz).1]
      exact (hη z hz).2.1.symm
    have he := hBack z hz r hr 0 h₀ i
    simpa only [bwd_zero_of_chart, sub_zero, mul_comm] using he
  have hP (i : ℕ) : ‖P i‖ ≤ 3 / 4 * C.rad (X i) :=
    norm_bwd_le_three_quarters_rad C hτ (by linarith) hx hpSmall (hdecay x hx.1 p hp) i
  have hPB (i : ℕ) : P i ∈ ball 0 (C.rad (X i)) :=
    mem_ball_zero_iff.mpr ((hP i).trans_lt (by linarith [C.rad_pos _ (hXR i)]))
  have hFB (i : ℕ) : F i a ∈ ball 0 (C.rad (Y i)) :=
    mem_ball_zero_iff.mpr
      ((norm_bwd_le_three_quarters_rad C hτ (by linarith) hy haSmall
        (hdecay y hy.1 (f a) (hfGraph a)) i).trans_lt (by linarith [C.rad_pos _ (hYR i)]))
  have hFOrb (i : ℕ) : C.chart (Y i) (F i a) = (⇑T.symm)^[i] (C.chart y (f a)) :=
    chart_bwd_eq_of_ball C hy.1 hFB i
  have hRead (i : ℕ) (hi : i ≤ N) :
      Q i ∈ ball 0 (C.rad (X i)) ∧ C.chart (X i) (Q i) = C.chart (Y i) (F i a) ∧
      ‖Q i - P i‖ ≤ τ⁻¹ * ((G : ℝ) * Real.exp δ) ^ i * d := by
    obtain ⟨b, hb, hbEq, hbD⟩ := nearby_backward_orbit_in_chart (I := I)
      C hτ hδ hx hG hLip hP (chart_bwd_eq_of_ball C hx.1 hPB) hNear i hi
    have hbQ : Q i = b := by
      change (C.chart (X i)).symm (C.chart (Y i) (F i a)) = b
      rw [hFOrb, ← hbEq, (C.chart (X i)).left_inv (C.ball_subset_source _ (hXR i) hb)]
    rw [hbQ]
    exact ⟨hb, hbEq.trans (hFOrb i).symm, hbD⟩
  have hReadDeriv (i : ℕ) (hi : i ≤ N) :
      ContDiffAt ℝ 1 (V i) a ∧
      ‖fderiv ℝ (V i) a‖ ≤ (C.rad (X i))⁻¹ * (C.rad (Y i))⁻¹ * (2 * Real.exp (-γ * i)) ∧
      ∀ᶠ u in 𝓝 a, F i u ∈ ball 0 (C.rad (Y i)) ∧ V i u ∈ ball 0 (C.rad (X i)) ∧
        C.chart (X i) (V i u) = C.chart (Y i) (F i u) := by
    have hLipF (u : Eu du) : dist (F i u) (F i a) ≤ (2 * Real.exp (-γ * i)) * dist u a := by
      have h := hBack y hy.1 _ (hfGraph u) _ (hfGraph a) i
      simp only [← dist_eq_norm] at h
      exact h.trans ((mul_le_mul_of_nonneg_left (by
        simpa only [NNReal.coe_ofNat] using hfLip.dist_le_mul u a) (Real.exp_pos _).le).trans_eq (by ring))
    exact fderiv_read_chart_le C (hXR i) (hYR i) (by positivity) hLipF
      (((contDiff_bwd C y i).comp hf).contDiffAt) (hFB i)
      ⟨Q i, (hRead i hi).1, (hRead i hi).2.1⟩ (hSmooth _ (hXR i) _ (hYR i))
  have hR (i : ℕ) (hi : i ≤ N) : ‖fderiv ℝ (V i) a‖ ≤ (2 * τ⁻¹ ^ 2) * q ^ i := by
    refine (hReadDeriv i hi).2.1.trans ?_
    calc
      _ ≤ (τ⁻¹ * Real.exp (δ * i)) * (τ⁻¹ * Real.exp (δ * i)) * (2 * Real.exp (-γ * i)) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul (inv_rad_symm_iterate_le C hτ hx i) (inv_rad_symm_iterate_le C hτ hy i)
            (inv_nonneg.mpr (C.rad_pos _ (hYR i)).le) (by positivity)) (by positivity)
      _ = _ := by
        dsimp [q]
        rw [← Real.exp_nat_mul]
        have hE : Real.exp (δ * (i : ℝ)) * Real.exp (δ * i) * Real.exp (-γ * i) =
            Real.exp ((i : ℝ) * (-(γ - 2 * δ))) := by
          rw [← Real.exp_add, ← Real.exp_add]
          congr 1
          ring
        calc
          _ = (2 * τ⁻¹ ^ 2) * (Real.exp (δ * (i : ℝ)) * Real.exp (δ * i) * Real.exp (-γ * i)) := by ring
          _ = _ := by rw [hE]
  have hInv (i : ℕ) (u : Eu du) : slopeResidual (L i) (D i (u, L (i + 1) u)) = 0 := by
    have hXi : T (X (i + 1)) = X i := by
      change T ((⇑T.symm)^[i + 1] x) = (⇑T.symm)^[i] x
      rw [Function.iterate_succ_apply', T.apply_symm_apply]
    have hNextG := (hη (X (i + 1)) (hXR (i + 1))).1
    have hHereG := (hη (X i) (hXR i)).1
    have hNext : P (i + 1) ∈ C.chartUnstable (X (i + 1)) :=
      bwd_mem_chartUnstableAtRate C x (γ := lam / 2) hp _
    rw [hNextG] at hNext
    have hNextS : (P (i + 1)).2 = η (X (i + 1)) (P (i + 1)).1 := hNext
    have heq : ((P (i + 1)).1, η (X (i + 1)) (P (i + 1)).1) = P (i + 1) :=
      Prod.ext rfl hNextS.symm
    have hh := slopeResidual_fderiv_fext_eq_zero C (γ := lam / 2)
      (hη _ (hXR (i + 1))).2.2.1 (hη _ (hXR i)).2.2.1 hNextG (by rw [hXi]; exact hHereG)
      (P (i + 1)).1 u
    rw [heq] at hh
    simpa only [fext_bwd_succ, X, P, L, D] using hh
  have hOrbit (i : ℕ) (hi : i < N) :
      fderiv ℝ (V i) a = (D' i).comp (fderiv ℝ (V (i + 1)) a) :=
    fderiv_read_orbit_step C hx.1 hy.1 F a i (fun u => fext_bwd_succ C y (f u) i)
      ((hReadDeriv i hi.le).2.2.mono (fun _ h => h.2))
      (hReadDeriv (i + 1) (by omega)).2.2 (hReadDeriv (i + 1) (by omega)).1
  have hG' : 1 ≤ (G : ℝ) * Real.exp δ :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast hG) (Real.one_le_exp hδ)
  have hB : 1 ≤ B := Real.one_le_rpow hG' C.α₂_pos.le
  have hTrack (i : ℕ) (hi : i < N) :
      ‖D' i - D i‖ ≤ (δ * τ⁻¹ ^ C.α₂ * B) * B ^ i * d ^ C.α₂ := by
    have hh := C.holder_fderiv _ (hXR (i + 1)) (Q (i + 1)) (P (i + 1))
    have hBase : 0 ≤ (G : ℝ) * Real.exp δ := zero_le_one.trans hG'
    have hPower : (((G : ℝ) * Real.exp δ) ^ (i + 1)) ^ C.α₂ = B ^ (i + 1) := by
      dsimp only [B]
      rw [← Real.rpow_natCast_mul hBase, mul_comm ((i + 1 : ℕ) : ℝ) C.α₂,
        Real.rpow_mul_natCast hBase]
    refine hh.trans ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _)
      (hRead (i + 1) (by omega)).2.2 C.α₂_pos.le) hδ).trans_eq ?_)
    rw [Real.mul_rpow (mul_nonneg (inv_nonneg.mpr hτ.le) (pow_nonneg hBase _)) dist_nonneg,
      Real.mul_rpow (inv_nonneg.mpr hτ.le) (pow_nonneg hBase _), hPower, pow_succ]
    ring
  refine ⟨⟨(hRead 0 (Nat.zero_le N)).1, (hRead 0 (Nat.zero_le N)).2.1⟩, fun u => ?_⟩
  have hDec (i : ℕ) (hi : i ≤ N) : ‖fderiv ℝ (V i) a u‖ ≤
      ((2 * τ⁻¹ ^ 2) * ‖u‖) * q ^ i :=
    ((fderiv ℝ (V i) a).le_opNorm u).trans
      ((mul_le_mul_of_nonneg_right (hR i hi) (norm_nonneg _)).trans_eq (by ring))
  have hStep (i : ℕ) (hi : i < N) :
      D' i (fderiv ℝ (V (i + 1)) a u) = fderiv ℝ (V i) a u :=
    congrArg (fun A : Eu du →L[ℝ] Coord du ds => A u) (hOrbit i hi).symm
  have hq : q ∈ Icc 0 1 :=
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith)⟩
  have hh := norm_slopeResidual_finite_orbit (L := L) (v := fun i => fderiv ℝ (V i) a u)
    (A := A) (D := D) (D' := D') (Λ := 1) (b := Real.exp δ) (δ := δ)
    (H := (2 * τ⁻¹ ^ 2) * ‖u‖) (q := q) (C := δ * τ⁻¹ ^ C.α₂ * B) (G := B) (d := d ^ C.α₂)
    zero_le_one (Real.exp_pos _).le hδ (by positivity) hq
    (mul_nonneg (mul_nonneg hδ (Real.rpow_nonneg (by positivity) _)) (zero_le_one.trans hB))
    hB (Real.rpow_nonneg dist_nonneg _) N
    (fun i _ => norm_fderiv_le_of_lipschitz ℝ (hη _ (hXR i)).2.2.2)
    (fun i _ s => ⟨C.lin_inr_fst _ s, C.lin_contract _ (hXR _) s⟩)
    (fun i _ => norm_fderiv_fext_sub_lin_le C hδ (hXR _) _) (fun i _ => hInv i)
    hTrack hStep hDec
  refine hh.trans_eq ?_
  dsimp only [q, B, d]
  ring

end RenormalisationCLT.Pesin.Maldonado
