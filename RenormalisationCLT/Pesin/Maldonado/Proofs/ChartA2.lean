import RenormalisationCLT.Pesin.Maldonado.Proofs.ChartA6
import RenormalisationCLT.Pesin.Unstable.LeafAssembly

/-!
# Applying the dominated unstable graph theorem in Lyapunov charts

The abstract chart bounds give a graph for backward decay at a rate between
the two blocks. This records the required rate in the definition of the chart set.
-/

open Filter MeasureTheory Set
open scoped ContDiff Topology NNReal

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado

open PesinCore
open PesinCore.DominatedSystem

variable {M : Type*} [MetricSpace M]

/-- The orbit of a point under positive and negative iterates of a homeomorphism. -/
def intOrbit (T : M ≃ₜ M) (x : M) (k : ℤ) : M := ((T.toEquiv : Equiv.Perm M) ^ k) x

@[simp] private theorem intOrbit_nat (T : M ≃ₜ M) (x : M) (n : ℕ) :
    intOrbit T x n = (⇑T)^[n] x := by
  simp [intOrbit, Equiv.Perm.coe_pow]

theorem intOrbit_neg_nat (T : M ≃ₜ M) (x : M) (n : ℕ) :
    intOrbit T x (-(n : ℤ)) = (⇑T.symm)^[n] x := by
  simp [intOrbit, ← inv_pow, Equiv.Perm.coe_pow]

variable [MeasurableSpace M]

theorem intOrbit_reg {T : M ≃ₜ M} {μ : Measure M} {lam δ : ℝ} {du ds : ℕ}
    (C : LyapunovCharts T μ lam δ du ds) {x : M} (hx : x ∈ C.reg) (k : ℤ) :
    intOrbit T x k ∈ C.reg := by
  cases k with
  | ofNat n =>
    change intOrbit T x (n : ℤ) ∈ C.reg
    rw [intOrbit_nat]
    induction n with
    | zero => exact hx
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (C.apply_mem_reg_iff _).mpr ih
  | negSucc n =>
    change intOrbit T x (-((n + 1 : ℕ) : ℤ)) ∈ C.reg
    rw [intOrbit_neg_nat]
    exact C.symm_iterate_mem_reg hx _

/-- Along a regular orbit the charts give the cut-off system of the dominated-graph theorem. -/
theorem exists_dominatedSystem_along_orbit {T : M ≃ₜ M} {μ : Measure M}
    {lam δ : ℝ} {du ds : ℕ} (C : LyapunovCharts T μ lam δ du ds) {x : M} (hx : x ∈ C.reg) :
    ∃ S : DominatedSystem (Eu du) (Eu ds),
      S.a = lam - δ ∧ S.b = δ ∧ S.δ = δ.toNNReal ∧
      (∀ k, S.F k = (C.fext (intOrbit T x k) : Coord du ds → Coord du ds)) ∧
      ∀ k p, S.h k p = C.fext (intOrbit T x k) p - C.lin (intOrbit T x k) p := by
  let X := intOrbit T x
  let Au (k : ℤ) : Eu du →L[ℝ] Eu du := (ContinuousLinearMap.fst ℝ (Eu du) (Eu ds)).comp
    ((C.lin (X k)).comp (ContinuousLinearMap.inl ℝ (Eu du) (Eu ds)))
  let Bs (k : ℤ) : Eu ds →L[ℝ] Eu ds := (ContinuousLinearMap.snd ℝ (Eu du) (Eu ds)).comp
    ((C.lin (X k)).comp (ContinuousLinearMap.inr ℝ (Eu du) (Eu ds)))
  have hA (k : ℤ) (u : Eu du) : Real.exp (lam - δ) * ‖u‖ ≤ ‖Au k u‖ :=
    C.lin_expand _ (intOrbit_reg C hx k) u
  have hinj (k : ℤ) : Function.Injective (Au k) := by
    intro u v huv
    have hb := hA k (u - v)
    rw [map_sub, huv, sub_self, norm_zero] at hb
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right hb (Real.exp_pos _)))
  let A (k : ℤ) : Eu du ≃L[ℝ] Eu du := (LinearEquiv.ofBijective
    (Au k : Eu du →ₗ[ℝ] Eu du) ⟨hinj k, LinearMap.injective_iff_surjective.mp (hinj k)⟩).toContinuousLinearEquiv
  have hinv (k : ℤ) : ‖((A k).symm : Eu du →L[ℝ] Eu du)‖ ≤ Real.exp (-(lam - δ)) := by
    apply ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le
    intro u
    have hh := hA k ((A k).symm u)
    change Real.exp (lam - δ) * ‖(A k).symm u‖ ≤ ‖A k ((A k).symm u)‖ at hh
    rw [(A k).apply_symm_apply] at hh
    change ‖(A k).symm u‖ ≤ _
    rw [Real.exp_neg, inv_mul_eq_div, le_div_iff₀' (Real.exp_pos _)]
    exact hh
  let S : DominatedSystem (Eu du) (Eu ds) :=
    { A := A
      B := Bs
      h := fun k p => C.fext (X k) p - C.lin (X k) p
      a := lam - δ
      b := δ
      δ := δ.toNNReal
      inv_bound := hinv
      B_bound := fun k => ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le
        (C.lin_contract _ (intOrbit_reg C hx k))
      h_lip := fun k => C.lipschitz_pert _ (intOrbit_reg C hx k)
      h_zero := fun k => by rw [C.fext_zero, map_zero, sub_zero] }
  refine ⟨S, rfl, rfl, rfl, ?_, fun _ _ => rfl⟩
  intro k
  funext p
  have hlin := ChartA.lin_apply C (X k) p
  have hvec : (A k p.1, Bs k p.2) = C.lin (X k) p := hlin.symm
  change (A k p.1, Bs k p.2) + (C.fext (X k) p - C.lin (X k) p) = C.fext (X k) p
  rw [hvec]
  abel

private theorem fderiv_graphMap_at_zero {du ds : ℕ} {S : DominatedSystem (Eu du) (Eu ds)}
    (r : S.Rate) (hθ : S.theta < 1) (hC : ∀ k, ContDiff ℝ 1 (S.h k))
    (hD : ∀ k, fderiv ℝ (S.h k) 0 = 0) (k : ℤ) :
    fderiv ℝ (graphMap r k) 0 = 0 := by
  have hGT (j : ℤ) : S.graphTransform j 0 0 = 0 := by
    have hN : S.blockN j 0 0 = 0 := by
      apply ContinuousLinearMap.ext
      intro u
      simp [blockN_apply]
    rw [graphTransform, hN, ContinuousLinearMap.zero_comp]
  have hPlane (n : ℕ) (j : ℤ) : plane r n j 0 = 0 := by
    induction n generalizing j with
    | zero => rfl
    | succ n ih =>
      simp only [plane, PesinUnstable.pre_zero, PesinUnstable.gpt_zero, hD, ih, hGT]
  have hbound (n : ℕ) : ‖fderiv ℝ (graphMap r k) 0‖ ≤ S.theta ^ n := by
    have h := norm_fderiv_graphMap_sub_plane r (fun j => (hC j).differentiable one_ne_zero)
      hθ k 0 n
    simpa only [hPlane, sub_zero] using h
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (theta_nonneg r) hθ
  have h0 := ge_of_tendsto' ht hbound
  exact norm_eq_zero.mp (le_antisymm h0 (norm_nonneg _))

set_option synthInstance.maxHeartbeats 80000 in
/-- The strong unstable set for a rate in the gap is a Hölder differentiable graph.
The contraction uses the lower expansion of the unstable linear block. -/
theorem exists_chartUnstableAtRate_graph {T : M ≃ₜ M} {μ : Measure M}
    {lam δ : ℝ} {du ds : ℕ} (C : LyapunovCharts T μ lam δ du ds)
    (hδ : 0 ≤ δ) (γ : ℝ) (hγs : Real.exp δ + δ < Real.exp γ)
    (hγu : Real.exp (γ - (lam - δ)) + δ * Real.exp (-γ) < 1)
    (hgap : Real.exp δ + 3 * δ < Real.exp (lam - δ)) :
    ∃ (α K : ℝ), 0 < α ∧ ∀ x ∈ C.reg, ∃ η : Eu du → Eu ds,
      C.chartUnstableAtRate x γ = {p | p.2 = η p.1} ∧ η 0 = 0 ∧
      fderiv ℝ η 0 = 0 ∧ LipschitzWith 1 η ∧ IsC1Hol α K η ∧
      ∀ p ∈ C.chartUnstableAtRate x γ, ∀ q ∈ C.chartUnstableAtRate x γ, ∀ n : ℕ,
        (Real.exp (lam - δ) - δ) ^ n * ‖C.bwd x n p - C.bwd x n q‖ ≤ ‖p - q‖ := by
  let A := Real.exp (lam - δ) - δ
  let θ := (Real.exp δ + 2 * δ) / A
  let K := 2 * δ / (A * (A ^ C.α₂ - θ))
  refine ⟨C.α₂, max 1 K, C.α₂_pos, ?_⟩
  intro x hx
  obtain ⟨S, ha, hb, hδS, hF, hS⟩ := exists_dominatedSystem_along_orbit C hx
  have hδ' : (S.δ : ℝ) = δ := by rw [hδS, Real.coe_toNNReal _ hδ]
  let r : S.Rate :=
    { γ := γ
      stable := by rw [hb, hδ']; exact hγs
      unstable := by rw [ha, hδ']; exact hγu }
  have htheta : S.theta < 1 := theta_lt_one r (by rw [ha, hb, hδ']; exact hgap)
  have hLam : S.lam = A := by rw [DominatedSystem.lam, ha, hδ']
  have hTheta : S.theta = θ := by rw [DominatedSystem.theta, hLam, hb, hδ']
  have hRate : Real.exp γ ≤ S.lam := by
    rw [DominatedSystem.lam, le_sub_iff_add_le]
    exact r.gap
  have hLamOne : 1 ≤ S.lam :=
    ((Real.one_le_exp hδ).trans (le_add_of_nonneg_right hδ)).trans (hγs.le.trans hRate)
  have hbunch : S.theta < S.lam ^ C.α₂ :=
    htheta.trans_le (Real.one_le_rpow hLamOne C.α₂_pos.le)
  have hSmooth (k : ℤ) : ContDiff ℝ 1 (S.h k) := by
    have heq : S.h k = fun p => C.fext (intOrbit T x k) p - C.lin (intOrbit T x k) p :=
      funext (hS k)
    rw [heq]
    exact (C.contDiff_fext _).sub (C.lin _).contDiff
  have hfixedDeriv (k : ℤ) (p : Coord du ds) :
      fderiv ℝ (S.h k) p = fderiv ℝ (C.fext (intOrbit T x k)) p - C.lin (intOrbit T x k) := by
    have heq : S.h k = fun p => C.fext (intOrbit T x k) p - C.lin (intOrbit T x k) p :=
      funext (hS k)
    rw [heq]
    exact (((C.contDiff_fext _).differentiable one_ne_zero p).hasFDerivAt.sub
      (C.lin _).hasFDerivAt).fderiv
  have hHolder (k : ℤ) (p q : Coord du ds) :
      ‖fderiv ℝ (S.h k) p - fderiv ℝ (S.h k) q‖ ≤ δ * ‖p - q‖ ^ C.α₂ := by
    rw [hfixedDeriv, hfixedDeriv]
    convert C.holder_fderiv (intOrbit T x k) (intOrbit_reg C hx k) p q using 2
    abel
  have hBack (k : ℕ) :
      S.F ((0 : ℤ) - (k : ℤ) - 1) = (C.fext ((⇑T.symm)^[k + 1] x) : Coord du ds → Coord du ds) := by
    rw [hF, show (0 : ℤ) - (k : ℤ) - 1 = -((k + 1 : ℕ) : ℤ) by push_cast; ring, intOrbit_neg_nat]
  have hOrbit (p : Coord du ds) : S.IsBackwardOrbit 0 (fun n => C.bwd x n p) := by
    intro k
    rw [hBack]
    exact (C.fext _).apply_symm_apply _
  have hUnique {p : Coord du ds} {z : ℕ → Coord du ds}
      (h0 : z 0 = p) (horbit : S.IsBackwardOrbit 0 z) : z = fun n => C.bwd x n p := by
    funext k
    induction k with
    | zero => exact h0
    | succ k ih =>
      have h := horbit k
      rw [hBack, ih] at h
      exact (C.fext _).injective (h.trans ((C.fext _).apply_symm_apply _).symm)
  have hset : C.chartUnstableAtRate x γ = S.unstableSet r.γ 0 := by
    ext p
    change GrowthBounded γ (fun n => C.bwd x n p) ↔
      ∃ z : ℕ → Coord du ds, z 0 = p ∧ S.IsBackwardOrbit 0 z ∧ GrowthBounded r.γ z
    constructor
    · intro h; exact ⟨_, rfl, hOrbit p, h⟩
    · rintro ⟨z, h0, hz, h⟩
      rw [hUnique h0 hz] at h
      exact h
  have hK (p q : Eu du) :
      ‖fderiv ℝ (graphMap r 0) p - fderiv ℝ (graphMap r 0) q‖ ≤ K * ‖p - q‖ ^ C.α₂ := by
    have h := holder_fderiv_graphMap r (fun k => (hSmooth k).differentiable one_ne_zero)
      htheta hδ C.α₂_pos.le hHolder hbunch 0 p q
    rwa [hLam, hTheta] at h
  refine ⟨graphMap r 0, ?_, graphMap_zero r 0, ?_, graphMap_lipschitz r 0, ?_, ?_⟩
  · rw [hset]
    ext p
    exact S.mem_unstableSet_iff r 0 p
  · apply fderiv_graphMap_at_zero r htheta hSmooth
    intro k
    rw [hfixedDeriv, C.fderiv_fext_zero, sub_self]
  · exact ⟨contDiff_graphMap r hSmooth htheta 0,
      fun p => (norm_fderiv_graphMap_le r 0 p).trans (le_max_left _ _),
      fun p q => (hK p q).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (Real.rpow_nonneg (norm_nonneg _) _))⟩
  · intro p hp q hq n
    have hc := S.backward_contraction r (hOrbit p) hp (hOrbit q) hq n
    rw [ha, hδ'] at hc
    exact hc

/-- The dominated unstable manifold theorem in the cut-off Lyapunov charts. -/
theorem unstable_manifold_theorem_proof (lam : ℝ) (hlam : 0 < lam) :
    ∃ δ₁ > 0, ∀ δ ∈ Ioo 0 δ₁, ∀ (T : M ≃ₜ M) (μ : Measure M) (du ds : ℕ)
      (C : LyapunovCharts T μ lam δ du ds), ∃ C₀ α₄ : ℝ, 0 < α₄ ∧ ∀ x ∈ C.reg,
      ∃ η : Eu du → Eu ds, C.chartUnstable x = {p | p.2 = η p.1} ∧ η 0 = 0 ∧
        fderiv ℝ η 0 = 0 ∧ LipschitzWith 1 η ∧ IsC1Hol α₄ C₀ η ∧
        ∀ z₁ ∈ C.chartUnstable x, ∀ z₂ ∈ C.chartUnstable x, ∀ n : ℕ,
          ‖C.bwd x n z₁ - C.bwd x n z₂‖ ≤ Real.exp ((-lam + Real.sqrt δ) * n) * ‖z₁ - z₂‖ := by
  obtain ⟨δ₁, hδ₁, hconst⟩ := graph_transform_cs_constants hlam
  let γ := lam / 2
  let s (t : ℝ) := Real.exp t + t
  let u (t : ℝ) := Real.exp (γ - (lam - t)) + t * Real.exp (-γ)
  let g (t : ℝ) := Real.exp (lam - t) - (Real.exp t + 3 * t)
  have hs0 : s 0 < Real.exp γ := by
    change Real.exp (0 : ℝ) + 0 < Real.exp γ
    rw [Real.exp_zero, add_zero]
    exact Real.one_lt_exp_iff.mpr (half_pos hlam)
  have hu0 : u 0 < 1 := by
    simpa [u] using Real.exp_lt_one_iff.mpr (show γ - lam < 0 by dsimp [γ]; linarith)
  have hg0 : 0 < g 0 := by
    simpa [g] using Real.one_lt_exp_iff.mpr hlam
  have hscont : Continuous s := by dsimp [s]; fun_prop
  have hucont : Continuous u := by dsimp [u]; fun_prop
  have hgcont : Continuous g := by dsimp [g]; fun_prop
  have hev : ∀ᶠ δ in 𝓝 (0 : ℝ), s δ < Real.exp γ ∧ u δ < 1 ∧ 0 < g δ :=
    (hscont.continuousAt.tendsto.eventually (eventually_lt_nhds hs0)).and
      ((hucont.continuousAt.tendsto.eventually (eventually_lt_nhds hu0)).and
        (hgcont.continuousAt.tendsto.eventually (eventually_gt_nhds hg0)))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp hev
  refine ⟨min δ₁ ε, lt_min hδ₁ hε, ?_⟩
  intro δ hδ T μ du ds C
  have hin : δ ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hδ.1.le]
    exact hδ.2.trans_le (min_le_right _ _)
  obtain ⟨hs, hu, hg⟩ := hball δ hin
  have hgap : Real.exp δ + 3 * δ < Real.exp (lam - δ) := sub_pos.mp hg
  let A := Real.exp (lam - δ) - δ
  let rate := Real.exp (-lam + Real.sqrt δ)
  have hA : 0 < A := by dsimp [A]; linarith [Real.exp_pos δ, hδ.1]
  have hr : A⁻¹ ≤ rate := by
    apply (inv_le_iff_one_le_mul₀ hA).mpr
    rw [mul_comm rate A]
    have hsmall := (hconst δ ⟨hδ.1, hδ.2.trans_le (min_le_left _ _)⟩).2.2
    have hrate1 : 1 ≤ Real.exp δ + δ :=
      (Real.one_le_exp hδ.1.le).trans (le_add_of_nonneg_right hδ.1.le)
    have hmle : Real.exp (lam - δ) - 2 * δ ≤ A := by
      dsimp [A]
      linarith [hδ.1]
    exact hrate1.trans (hsmall.trans (mul_le_mul_of_nonneg_right hmle (Real.exp_pos _).le))
  obtain ⟨α, K, hα, hgraphs⟩ := exists_chartUnstableAtRate_graph C hδ.1.le γ hs hu hgap
  refine ⟨K, α, hα, fun x hx => ?_⟩
  obtain ⟨η, hgraph, hzero, hDzero, hLip, hHol, hcontr⟩ := hgraphs x hx
  refine ⟨η, hgraph, hzero, hDzero, hLip, hHol, fun p hp q hq n => ?_⟩
  have hpow : 0 < A ^ n := pow_pos hA n
  calc
    _ ≤ (A ^ n)⁻¹ * ‖p - q‖ := by
      rw [inv_mul_eq_div, le_div_iff₀' hpow]
      exact hcontr p hp q hq n
    _ = A⁻¹ ^ n * ‖p - q‖ := by rw [inv_pow]
    _ ≤ rate ^ n * ‖p - q‖ :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (inv_nonneg.mpr hA.le) hr n) (norm_nonneg _)
    _ = _ := by rw [← Real.exp_nat_mul, mul_comm (n : ℝ)]

/-- On a disc that stays in the adjacent chart domains, chart contraction yields
Riemannian contraction. The prefactor accounts for changing coordinates at both endpoints. -/
theorem unstable_contraction_small (lam : ℝ) (hlam : 0 < lam) :
    ∃ δ₁ > 0, ∀ δ ∈ Ioo 0 δ₁, ∀ (T : M ≃ₜ M) (μ : Measure M) (du ds : ℕ)
      (C : LyapunovCharts T μ lam δ du ds), ∀ x ∈ C.reg,
      ∀ y ∈ C.localUnstable x (Real.exp (-δ) * C.rad x),
      ∀ n : ℕ, dist ((⇑T.symm)^[n] x) ((⇑T.symm)^[n] y) ≤
        (C.rad x)⁻¹ ^ 2 * Real.exp (-(lam / 2) * n) * dist x y := by
  obtain ⟨δ₀, hδ₀, hgraph⟩ := unstable_manifold_theorem_proof (M := M) lam hlam
  refine ⟨min δ₀ (min (lam / 4) ((lam / 4) ^ 2)), by positivity, ?_⟩
  intro δ hδ T μ du ds C x hx y hy n
  obtain ⟨K, α, _, hexists⟩ := hgraph δ ⟨hδ.1, hδ.2.trans_le (min_le_left _ _)⟩ T μ du ds C
  obtain ⟨η, hη, hη0, _, hηLip, _, hbound⟩ := hexists x hx
  obtain ⟨p, hp, rfl⟩ := hy
  have hδQuarter : δ ≤ lam / 4 := hδ.2.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hsqrt : Real.sqrt δ ≤ lam / 4 := by
    exact Real.sqrt_le_iff.mpr ⟨by positivity,
      hδ.2.le.trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  have hγ : δ ≤ lam - Real.sqrt δ := by linarith
  have hγhalf : lam / 2 ≤ lam - Real.sqrt δ - δ := by linarith
  have hpη : p.2 = η p.1 := by
    have hm := hp.1
    rw [hη] at hm
    exact hm
  have hpnorm : ‖p‖ = ‖p.1‖ := by
    rw [ChartA.norm_coord]
    refine max_eq_left ?_
    rw [hpη]
    simpa [hη0] using hηLip.dist_le_mul p.1 0
  have hpR : ‖p‖ < Real.exp (-δ) * C.rad x := hpnorm ▸ hp.2
  have hrad : 0 < C.rad x := C.rad_pos _ hx
  have hpBall : p ∈ Metric.ball (0 : Coord du ds) (C.rad x) := by
    rw [Metric.mem_ball, dist_zero_right]
    exact hpR.trans_le (mul_le_of_le_one_left hrad.le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hδ.1.le)))
  have hzero : (0 : Coord du ds) ∈ C.chartUnstable x := by
    rw [hη]
    exact hη0.symm
  have hback0 (k : ℕ) : C.bwd x k 0 = 0 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      change (C.fext ((⇑T.symm)^[k + 1] x)).symm (C.bwd x k 0) = 0
      rw [ih]
      have h := (C.fext ((⇑T.symm)^[k + 1] x)).symm_apply_apply (0 : Coord du ds)
      rw [C.fext_zero] at h
      exact h
  have hdecay (k : ℕ) : ‖C.bwd x k p‖ ≤ ‖p‖ * Real.exp (-(lam - Real.sqrt δ) * k) := by
    have h := hbound p hp.1 0 hzero k
    rw [hback0, sub_zero, sub_zero] at h
    rw [show -(lam - Real.sqrt δ) = -lam + Real.sqrt δ by ring, mul_comm]
    exact h
  have hd : ‖p‖ ≤ (C.rad x)⁻¹ * dist x (C.chart x p) := by
    have h := C.dist_le_chart x hx 0 (Metric.mem_ball_self hrad) p hpBall
    rw [C.chart_zero x hx, dist_zero_left] at h
    exact h
  calc
    _ ≤ (C.rad x)⁻¹ * ‖p‖ * Real.exp (-(lam - Real.sqrt δ - δ) * n) :=
      C.backward_dist_le_of_bwd_decay hx p hδ.1.le hγ hpR hdecay n
    _ ≤ (C.rad x)⁻¹ * ((C.rad x)⁻¹ * dist x (C.chart x p)) * Real.exp (-(lam / 2) * n) := by
      gcongr
    _ = _ := by ring

end RenormalisationCLT.Pesin.Maldonado
