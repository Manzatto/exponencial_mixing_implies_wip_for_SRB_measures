import RenormalisationCLT.Pesin.Maldonado.Proofs.UnstableOrbits
import RenormalisationCLT.Pesin.Maldonado.Proofs.ChartBTransverseResidual

/-! Forward invariance of chart graph tangent planes and differentiating a
backward plaque orbit read in the charts of another orbit. -/

open Set Filter Metric MeasureTheory Topology
open scoped ContDiff

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado

private theorem symm_iterate_add_one_apply {M : Type*} [TopologicalSpace M]
    (T : M ≃ₜ M) (x : M) (n : ℕ) : (⇑T.symm)^[n + 1] (T x) = (⇑T.symm)^[n] x := by
  rw [Function.iterate_succ_apply, T.symm_apply_apply]

variable {M : Type*} [MetricSpace M] [MeasurableSpace M]
  {T : M ≃ₜ M} {μ : Measure M} {lam δ : ℝ} {du ds : ℕ}
  (C : LyapunovCharts T μ lam δ du ds)

/-- Moving forward once and then backward at least once gives the backward
chart orbit starting from the original point. -/
theorem bwd_fext_succ (x : M) (p : Coord du ds) (n : ℕ) :
    C.bwd (T x) (n + 1) (C.fext x p) = C.bwd x n p := by
  induction n with
  | zero =>
    change (C.fext (T.symm (T x))).symm (C.fext x p) = p
    rw [T.symm_apply_apply, Homeomorph.symm_apply_apply]
  | succ n ih =>
    change (C.fext ((⇑T.symm)^[n + 1 + 1] (T x))).symm
      (C.bwd (T x) (n + 1) (C.fext x p)) =
      (C.fext ((⇑T.symm)^[n + 1] x)).symm (C.bwd x n p)
    rw [symm_iterate_add_one_apply, ih]

/-- The forward map sends the unstable graph into the unstable graph at the
next point, for the same threshold on the exponential decay rate. -/
theorem fext_mem_chartUnstableAtRate (x : M) {γ : ℝ} {p : Coord du ds}
    (hp : p ∈ C.chartUnstableAtRate x γ) :
    C.fext x p ∈ C.chartUnstableAtRate (T x) γ := by
  obtain ⟨K, hK⟩ := hp
  let K' := max ‖C.fext x p‖ (K * Real.exp γ)
  refine ⟨K', ?_⟩
  intro n
  cases n with
  | zero =>
    simp only [LyapunovCharts.bwd, id_eq, Nat.cast_zero, mul_zero, neg_zero, Real.exp_zero, mul_one]
    exact le_max_left _ _
  | succ n =>
    rw [bwd_fext_succ]
    calc
      _ ≤ K * Real.exp (-(γ * n)) := hK n
      _ = (K * Real.exp γ) * Real.exp (-(γ * (n + 1 : ℕ))) := by
        rw [mul_assoc, ← Real.exp_add, Nat.cast_succ]
        congr 2
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

/-- Re-starting a backward chart orbit at time minus k gives its shifted
coordinate sequence. -/
theorem bwd_shift (x : M) (p : Coord du ds) (k n : ℕ) :
    C.bwd ((⇑T.symm)^[k] x) n (C.bwd x k p) = C.bwd x (n + k) p := by
  induction n with
  | zero => simp [LyapunovCharts.bwd]
  | succ n ih =>
    simp only [LyapunovCharts.bwd, Function.comp_apply, ih, ← Function.iterate_add_apply,
      Nat.succ_add]

theorem bwd_mem_chartUnstableAtRate (x : M) {γ : ℝ} {p : Coord du ds}
    (hp : p ∈ C.chartUnstableAtRate x γ) (k : ℕ) :
    C.bwd x k p ∈ C.chartUnstableAtRate ((⇑T.symm)^[k] x) γ := by
  obtain ⟨K, hK⟩ := hp
  refine ⟨K * Real.exp (-(γ * k)), fun n => ?_⟩
  rw [bwd_shift]
  refine (hK (n + k)).trans_eq ?_
  rw [mul_assoc, ← Real.exp_add, Nat.cast_add]
  congr 2
  ring

theorem fext_bwd_succ (x : M) (p : Coord du ds) (i : ℕ) :
    C.fext ((⇑T.symm)^[i+1] x) (C.bwd x (i+1) p) = C.bwd x i p := by
  exact (C.fext ((⇑T.symm)^[i+1] x)).apply_symm_apply _

/-- A finite backward chart map is globally C¹. -/
theorem contDiff_bwd (x : M) (i : ℕ) : ContDiff ℝ 1 (C.bwd x i) := by
  induction i with
  | zero => exact contDiff_id
  | succ i hi => exact (C.contDiff_fext_symm ((⇑T.symm)^[i + 1] x)).comp hi

set_option synthInstance.maxHeartbeats 120000 in
/-- Differentiating equality of two graph parametrizations identifies the
transported tangent graph, without a global invertibility assumption. -/
theorem slopeResidual_fderiv_graph_eq_zero {F : Coord du ds → Coord du ds}
    {f g : Eu du → Eu ds} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (a v : Eu du) (hF : ContDiffAt ℝ 1 F (a, f a))
    (hGraph : ∀ u, (F (u, f u)).2 = g (F (u, f u)).1) :
    slopeResidual (fderiv ℝ g (F (a, f a)).1)
      (fderiv ℝ F (a, f a) (v, fderiv ℝ f a v)) = 0 := by
  let Q (u : Eu du) : Coord du ds := F (u, f u)
  have hQ : HasFDerivAt Q ((fderiv ℝ F (a, f a)).comp (graphCLM (fderiv ℝ f a))) a :=
    (hF.differentiableAt one_ne_zero).hasFDerivAt.comp a
      ((hasFDerivAt_id a).prodMk (hf.differentiable one_ne_zero a).hasFDerivAt)
  have hEq := (hQ.snd.fderiv).symm.trans
    ((congrArg (fun h : Eu du → Eu ds => fderiv ℝ h a) (funext hGraph)).trans
      ((hg.differentiable one_ne_zero (Q a).1).hasFDerivAt.comp a hQ.fst).fderiv)
  rw [slopeResidual_apply, sub_eq_zero]
  exact congrArg (fun h : Eu du →L[ℝ] Eu ds => h v) hEq

/-- Differentiating invariance of the unstable graph gives invariance of its
tangent graph in the consecutive Lyapunov coordinates. -/
theorem slopeResidual_fderiv_fext_eq_zero {x : M}
    {f g : Eu du → Eu ds} {γ : ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hfx : C.chartUnstableAtRate x γ = {p | p.2 = f p.1})
    (hgy : C.chartUnstableAtRate (T x) γ = {p | p.2 = g p.1})
    (a v : Eu du) :
    let z : Coord du ds := (a, f a)
    let r := (C.fext x z).1
    slopeResidual (fderiv ℝ g r)
      (fderiv ℝ (C.fext x) z (v, fderiv ℝ f a v)) = 0 := by
  dsimp only
  apply slopeResidual_fderiv_graph_eq_zero hf hg a v (C.contDiff_fext x).contDiffAt
  intro u
  have hv : C.fext x (u, f u) ∈ C.chartUnstableAtRate (T x) γ := by
    have hu : (u, f u) ∈ C.chartUnstableAtRate x γ := by rw [hfx]; rfl
    exact fext_mem_chartUnstableAtRate C x hu
  rwa [hgy] at hv

set_option synthInstance.maxHeartbeats 120000 in
/-- The derivative error from the linear part has norm at most the precision of
the chart. -/
theorem norm_fderiv_fext_sub_lin_le {x : M} (hδ : 0 ≤ δ) (hx : x ∈ C.reg)
    (p : Coord du ds) : ‖fderiv ℝ (C.fext x) p - C.lin x‖ ≤ δ := by
  have h := norm_fderiv_le_of_lipschitz ℝ (E := Coord du ds) (F := Coord du ds)
    (x₀ := p) (C.lipschitz_pert x hx)
  have hDer : fderiv ℝ (fun v => C.fext x v - C.lin x v) p =
      fderiv ℝ (C.fext x) p - C.lin x :=
    (((C.contDiff_fext x).differentiable one_ne_zero p).hasFDerivAt.sub
      (C.lin x).hasFDerivAt).fderiv
  change ‖fderiv ℝ (fun v => C.fext x v - C.lin x v) p‖ ≤ (δ.toNNReal : ℝ) at h
  rw [hDer, Real.coe_toNNReal _ hδ] at h
  exact h

/-- A backward chart orbit which stays strictly inside the chart radii is the
actual backward orbit of its initial image. -/
theorem chart_bwd_eq_of_ball {x : M} (hx : x ∈ C.reg) {p : Coord du ds}
    (hBall : ∀ n : ℕ, C.bwd x n p ∈ ball 0 (C.rad ((⇑T.symm)^[n] x))) (n : ℕ) :
    C.chart ((⇑T.symm)^[n] x) (C.bwd x n p) = (⇑T.symm)^[n] (C.chart x p) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h := (C.chart_fext _ (C.symm_iterate_mem_reg hx (n + 1)) _ (hBall (n + 1))).2
    have hStep : T ((⇑T.symm)^[n + 1] x) = (⇑T.symm)^[n] x := by
      rw [Function.iterate_succ_apply', T.apply_symm_apply]
    rw [hStep, fext_bwd_succ, ih] at h
    rw [Function.iterate_succ_apply' (f := ⇑T.symm) n (C.chart x p)]
    exact (T.symm_apply_eq.mpr h).symm

end RenormalisationCLT.Pesin.Maldonado
