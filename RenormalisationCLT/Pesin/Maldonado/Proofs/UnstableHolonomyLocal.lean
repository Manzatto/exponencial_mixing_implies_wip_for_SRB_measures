import RenormalisationCLT.Pesin.Maldonado.Proofs.UnstableHolonomyTracking
import RenormalisationCLT.Pesin.Maldonado.Proofs.UnstableHolonomyDistortion

/-! Local projected maps obtained by matching backward transversal coordinates. -/

open Set MeasureTheory
open scoped ContDiff

noncomputable section

set_option synthInstance.maxHeartbeats 120000

namespace RenormalisationCLT.Pesin.Maldonado

variable {du ds : ℕ}

/-- Reading the second coordinate on a transverse graph commutes with the chart
map through a homeomorphism of the two projected bases. -/
def csBaseTransport (e : Coord du ds ≃ₜ Coord du ds) {g h : Eu ds → Eu du}
    (hg : Continuous g) (hh : Continuous h)
    (hGraph : ∀ p : Coord du ds, p.1 = g p.2 ↔ (e p).1 = h (e p).2) :
    Eu ds ≃ₜ Eu ds where
  toFun b := (e (g b, b)).2
  invFun b := (e.symm (h b, b)).2
  left_inv b := by
    have hEq := (hGraph (g b, b)).mp rfl
    have he : (h (e (g b, b)).2, (e (g b, b)).2) = e (g b, b) := Prod.ext hEq.symm rfl
    change (e.symm (h (e (g b, b)).2, (e (g b, b)).2)).2 = b
    rw [he, e.symm_apply_apply]
  right_inv b := by
    have hEq := (hGraph (e.symm (h b, b))).mpr (by rw [e.apply_symm_apply])
    have he : (g (e.symm (h b, b)).2, (e.symm (h b, b)).2) = e.symm (h b, b) := Prod.ext hEq.symm rfl
    change (e (g (e.symm (h b, b)).2, (e.symm (h b, b)).2)).2 = b
    rw [he, e.apply_symm_apply]
  continuous_toFun := (e.continuous.comp (hg.prodMk continuous_id)).snd
  continuous_invFun := (e.symm.continuous.comp (hh.prodMk continuous_id)).snd

/-- The derivative of the projected change of base is the stable projection
of the ambient differential on the starting transverse tangent graph. -/
theorem hasFDerivAt_csBaseTransport (e : Coord du ds ≃ₜ Coord du ds) {g h : Eu ds → Eu du}
    (hg : Continuous g) (hh : Continuous h)
    (hGraph : ∀ p : Coord du ds, p.1 = g p.2 ↔ (e p).1 = h (e p).2)
    (b : Eu ds) (he : DifferentiableAt ℝ e (g b, b)) (hgD : DifferentiableAt ℝ g b) :
    HasFDerivAt (csBaseTransport e hg hh hGraph)
      (csProjected (fderiv ℝ e (g b, b)) (fderiv ℝ g b)) b := by
  have hG : HasFDerivAt (fun a : Eu ds => (g a, a)) (csGraphCLM (fderiv ℝ g b)) b :=
    hgD.hasFDerivAt.prodMk (hasFDerivAt_id b)
  exact (ContinuousLinearMap.snd ℝ (Eu du) (Eu ds)).hasFDerivAt.comp b
    (he.hasFDerivAt.comp (f := fun a : Eu ds => (g a, a)) b hG)

variable {M : Type*} [MetricSpace M] [MeasurableSpace M]
  {T : M ≃ₜ M} {μ : Measure M} {lam δ : ℝ}
  (C : LyapunovCharts T μ lam δ du ds)

/-- Finite forward chart dynamics is a smooth coordinate map. -/
theorem contDiff_fwd_of_charts (x : M) (n : ℕ) : ContDiff ℝ 1 (C.fwd x n) := by
  induction n with
  | zero => exact contDiff_id
  | succ n ih =>
    exact (C.contDiff_fext ((⇑T)^[n] x)).comp ih

/-- The finite model chart dynamics has inverse the corresponding backward chart dynamics. -/
def fwdChartHomeomorph (x : M) (n : ℕ) : Coord du ds ≃ₜ Coord du ds where
  toFun := C.fwd x n
  invFun := C.bwd ((⇑T)^[n] x) n
  left_inv := C.bwd_fwd x n
  right_inv := by
    intro z
    have h := C.fwd_bwd ((⇑T)^[n] x) n z
    have he : (⇑T.symm)^[n] ((⇑T)^[n] x) = x :=
      (show Function.LeftInverse (⇑T.symm) (⇑T) from T.symm_apply_apply).iterate n x
    rwa [he] at h
  continuous_toFun := (contDiff_fwd_of_charts C x n).continuous
  continuous_invFun := (contDiff_bwd C _ n).continuous

/-- A complete backward graph for the terminal transversal determines an
invertible change of base from backward to terminal coordinates. -/
def fwdTransversalBase (x : M) (n : ℕ) {g φ : Eu ds → Eu du} (hg : Continuous g) (hφ : Continuous φ)
    (hGraph : ∀ p : Coord du ds, p.1 = g p.2 ↔
      (C.fwd x n p).1 = φ (C.fwd x n p).2) : Eu ds ≃ₜ Eu ds :=
  csBaseTransport (fwdChartHomeomorph C x n) hg hφ hGraph

/-- The model map from one terminal transversal to another is obtained by
using the same centre-stable coordinate in the two backward graphs. -/
def modelUnstableHolonomy (x : M) (n : ℕ) {g₁ g₂ φ₁ φ₂ : Eu ds → Eu du}
    (hg₁ : Continuous g₁) (hg₂ : Continuous g₂) (hφ₁ : Continuous φ₁) (hφ₂ : Continuous φ₂)
    (h₁ : ∀ p : Coord du ds, p.1 = g₁ p.2 ↔ (C.fwd x n p).1 = φ₁ (C.fwd x n p).2)
    (h₂ : ∀ p : Coord du ds, p.1 = g₂ p.2 ↔ (C.fwd x n p).1 = φ₂ (C.fwd x n p).2) :
    Eu ds ≃ₜ Eu ds :=
  (fwdTransversalBase C x n hg₁ hφ₁ h₁).symm.trans (fwdTransversalBase C x n hg₂ hφ₂ h₂)

/-- Evaluating the model holonomy amounts to projecting backward on the first
transversal, reading the matching point on the second, and transporting it forward. -/
theorem modelUnstableHolonomy_apply (x : M) (n : ℕ) {g₁ g₂ φ₁ φ₂ : Eu ds → Eu du}
    (hg₁ : Continuous g₁) (hg₂ : Continuous g₂) (hφ₁ : Continuous φ₁) (hφ₂ : Continuous φ₂)
    (h₁ : ∀ p : Coord du ds, p.1 = g₁ p.2 ↔ (C.fwd x n p).1 = φ₁ (C.fwd x n p).2)
    (h₂ : ∀ p : Coord du ds, p.1 = g₂ p.2 ↔ (C.fwd x n p).1 = φ₂ (C.fwd x n p).2)
    (b : Eu ds) :
    let c := (C.bwd ((⇑T)^[n] x) n (φ₁ b, b)).2
    modelUnstableHolonomy C x n hg₁ hg₂ hφ₁ hφ₂ h₁ h₂ b = (C.fwd x n (g₂ c, c)).2 := rfl

/-- When the two backward graphs and the input transversal are smooth, so is
the model holonomy. No inverse function estimate is needed for smoothness. -/
theorem contDiff_modelUnstableHolonomy (x : M) (n : ℕ) {g₁ g₂ φ₁ φ₂ : Eu ds → Eu du}
    (hg₁ : Continuous g₁) (hg₂ : ContDiff ℝ 1 g₂) (hφ₁ : ContDiff ℝ 1 φ₁) (hφ₂ : Continuous φ₂)
    (h₁ : ∀ p : Coord du ds, p.1 = g₁ p.2 ↔ (C.fwd x n p).1 = φ₁ (C.fwd x n p).2)
    (h₂ : ∀ p : Coord du ds, p.1 = g₂ p.2 ↔ (C.fwd x n p).1 = φ₂ (C.fwd x n p).2) :
    ContDiff ℝ 1 (modelUnstableHolonomy C x n hg₁ hg₂.continuous hφ₁.continuous hφ₂ h₁ h₂) := by
  let c (b : Eu ds) : Eu ds := (C.bwd ((⇑T)^[n] x) n (φ₁ b, b)).2
  have hc : ContDiff ℝ 1 c := ((contDiff_bwd C _ n).comp (hφ₁.prodMk contDiff_id)).snd
  exact ((contDiff_fwd_of_charts C x n).comp ((hg₂.comp hc).prodMk hc)).snd

/-- The model holonomy is close to the exact target whenever the two
backward points on the chosen leaf have small coordinate separation. -/
theorem norm_modelUnstableHolonomy_sub_le
    {x : M} (hx : x ∈ C.reg) (hδ : 0 ≤ δ) (n : ℕ) (F : CSGraphFoliation du ds)
    {g₁ g₂ φ₁ φ₂ : Eu ds → Eu du}
    (hg₁ : Continuous g₁) (hg₂ : LipschitzWith 1 g₂) (hφ₁ : Continuous φ₁) (hφ₂ : Continuous φ₂)
    (h₁ : ∀ p : Coord du ds, p.1 = g₁ p.2 ↔ (C.fwd x n p).1 = φ₁ (C.fwd x n p).2)
    (h₂ : ∀ p : Coord du ds, p.1 = g₂ p.2 ↔ (C.fwd x n p).1 = φ₂ (C.fwd x n p).2)
    (p q : Coord du ds) (hp : p.1 = g₁ p.2) (hq : q.1 = g₂ q.2)
    (hLeaf : F.Φ (C.fwd x n q) = φ₂)
    (hGraph : ∀ z ∈ C.reg, ∀ k ≤ n, ∀ w, ∃ g : Eu ds → Eu du,
      LipschitzWith 1 g ∧ C.fakeLeaf z k F w = {a | a.1 = g a.2}) :
    ‖modelUnstableHolonomy C x n hg₁ hg₂.continuous hφ₁ hφ₂ h₁ h₂ (C.fwd x n p).2 -
        (C.fwd x n q).2‖ ≤ (Real.exp δ + δ) ^ n * ‖p - q‖ := by
  let v : Coord du ds := (g₂ p.2, p.2)
  have hp' := (h₁ p).mp hp
  have hv : v ∈ C.fakeLeaf x n F q := by
    change (C.fwd x n v).1 = F.Φ (C.fwd x n q) (C.fwd x n v).2
    rw [hLeaf]
    exact (h₂ v).mp rfl
  have hvq : ‖v - q‖ ≤ ‖p - q‖ := by
    have h := hg₂.dist_le_mul p.2 q.2
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← hq] at h
    change max ‖g₂ p.2 - q.1‖ ‖p.2 - q.2‖ ≤ _
    rw [max_eq_right h]
    exact norm_snd_le (p - q)
  have hOut : modelUnstableHolonomy C x n hg₁ hg₂.continuous hφ₁ hφ₂ h₁ h₂ (C.fwd x n p).2 =
      (C.fwd x n v).2 := by
    rw [modelUnstableHolonomy_apply, show (φ₁ (C.fwd x n p).2, (C.fwd x n p).2) = C.fwd x n p
      from Prod.ext hp'.symm rfl, C.bwd_fwd]
  rw [hOut]
  have hStep := norm_fwd_sub_le_of_pullback_transversal C hx hδ F n q v hv hGraph n le_rfl
  rw [norm_sub_rev (C.fwd x n q), norm_sub_rev q] at hStep
  exact (norm_snd_le (C.fwd x n v - C.fwd x n q)).trans
    (hStep.trans (mul_le_mul_of_nonneg_left hvq (pow_nonneg (add_nonneg (Real.exp_pos _).le hδ) _)))

open ChartBA10 in
/-- The determinant of a projected holonomy is the ratio of the two projected
forward determinants at their common backward coordinate. -/
theorem abs_det_of_transverse_base_maps
    (P₁ P₂ : Eu ds ≃ₜ Eu ds) (c : Eu ds) {D₁ D₂ Dh : Eu ds →L[ℝ] Eu ds}
    (hP₁ : HasFDerivAt P₁ D₁ c) (hP₂ : HasFDerivAt P₂ D₂ c)
    (hDer : HasFDerivAt (P₁.symm.trans P₂) Dh (P₁ c)) (h₁ : cdet D₁ ≠ 0) :
    |cdet Dh| = |cdet D₂| / |cdet D₁| := by
  have hComp := hDer.comp c hP₁
  have hEq : (⇑(P₁.symm.trans P₂) ∘ ⇑P₁ : Eu ds → Eu ds) = P₂ := by
    funext a
    exact congrArg P₂ (P₁.symm_apply_apply a)
  rw [hEq] at hComp
  have hDet : cdet (Dh ∘L D₁) = cdet D₂ := congrArg cdet (hComp.unique hP₂)
  rw [cdet_comp] at hDet
  apply (eq_div_iff (abs_ne_zero.mpr h₁)).mpr
  rw [← abs_mul, hDet]

end RenormalisationCLT.Pesin.Maldonado
