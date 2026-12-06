import RenormalisationCLT.Pesin.Maldonado.Basic
import Mathlib.MeasureTheory.Function.Jacobian

/-! The determinant ratio and its integrated form for fake centre-stable holonomies. -/

open Set Filter MeasureTheory MeasureTheory.Measure
open scoped ENNReal Topology

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- The derivative of a holonomy is determined by the two projected terminal
coordinate maps. The identity between them only needs to hold near the point
at which the derivative is taken. -/
theorem abs_det_holonomy_eq_ratio {p₁ p₂ h : E → E} {x : E} {D₁ D₂ Dh : E →L[ℝ] E}
    (hp₁ : HasFDerivAt p₁ D₁ x) (hp₂ : HasFDerivAt p₂ D₂ (h x))
    (hh : HasFDerivAt h Dh x) (hEq : p₂ ∘ h =ᶠ[𝓝 x] p₁)
    (h₂ : LinearMap.det (D₂ : E →ₗ[ℝ] E) ≠ 0) :
    |LinearMap.det (Dh : E →ₗ[ℝ] E)| =
      |LinearMap.det (D₁ : E →ₗ[ℝ] E)| / |LinearMap.det (D₂ : E →ₗ[ℝ] E)| := by
  have hDer : D₂ ∘L Dh = D₁ := by
    rw [← (hp₂.comp x hh).fderiv, hEq.fderiv_eq, hp₁.fderiv]
  have hDet : LinearMap.det (D₂ : E →ₗ[ℝ] E) * LinearMap.det (Dh : E →ₗ[ℝ] E) =
      LinearMap.det (D₁ : E →ₗ[ℝ] E) := by
    rw [← LinearMap.det_comp]
    exact congrArg (fun A : E →L[ℝ] E => LinearMap.det (A : E →ₗ[ℝ] E)) hDer
  apply (eq_div_iff (abs_ne_zero.mpr h₂)).2
  rw [mul_comm, ← abs_mul, hDet]

omit [FiniteDimensional ℝ E] in
/-- The difference of projected log Jacobians is the log Jacobian of the
holonomy, provided both projected derivatives are invertible. -/
theorem log_abs_det_holonomy_eq_sub {p₁ p₂ h : E → E} {x : E} {D₁ D₂ Dh : E →L[ℝ] E}
    (hp₁ : HasFDerivAt p₁ D₁ x) (hp₂ : HasFDerivAt p₂ D₂ (h x))
    (hh : HasFDerivAt h Dh x) (hEq : p₂ ∘ h =ᶠ[𝓝 x] p₁)
    (h₁ : LinearMap.det (D₁ : E →ₗ[ℝ] E) ≠ 0)
    (h₂ : LinearMap.det (D₂ : E →ₗ[ℝ] E) ≠ 0) :
    Real.log |LinearMap.det (Dh : E →ₗ[ℝ] E)| =
      Real.log |LinearMap.det (D₁ : E →ₗ[ℝ] E)| - Real.log |LinearMap.det (D₂ : E →ₗ[ℝ] E)| := by
  rw [abs_det_holonomy_eq_ratio hp₁ hp₂ hh hEq h₂, Real.log_div (abs_ne_zero.mpr h₁) (abs_ne_zero.mpr h₂)]

/-- The change-of-variables formula turns the two pointwise Jacobian bounds into
the multiplicative volume comparison used in the integrated version of (F2). -/
theorem approxMul_addHaar_image_of_log_det_bounds [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [IsAddHaarMeasure μ] {S : Set E} (hS : MeasurableSet S)
    {h : E → E} {Dh : E → (E →L[ℝ] E)}
    (hh : ∀ x ∈ S, HasFDerivWithinAt h (Dh x) S x) (hinj : InjOn h S) {a : ℝ} (ha : 0 < a)
    (hdet : ∀ x ∈ S, LinearMap.det (Dh x : E →ₗ[ℝ] E) ≠ 0)
    (hlog : ∀ x ∈ S, |Real.log (|LinearMap.det (Dh x : E →ₗ[ℝ] E)|)| ≤ Real.log a) :
    ApproxMul a (μ S) (μ (h '' S)) := by
  let J (x : E) : ℝ := |LinearMap.det (Dh x : E →ₗ[ℝ] E)|
  have hArea : (∫⁻ x in S, ENNReal.ofReal (J x) ∂μ) = μ (h '' S) :=
    lintegral_abs_det_fderiv_eq_addHaar_image μ hS hh hinj
  have hJac : ∀ x ∈ S, a⁻¹ ≤ J x ∧ J x ≤ a := by
    intro x hx
    have hp : 0 < J x := abs_pos.mpr (hdet x hx)
    have ⟨hlo, hhi⟩ := abs_le.mp (hlog x hx)
    have he₁ := Real.exp_le_exp.mpr hlo
    have he₂ := Real.exp_le_exp.mpr hhi
    rw [Real.exp_neg, Real.exp_log ha, Real.exp_log hp] at he₁
    rw [Real.exp_log hp, Real.exp_log ha] at he₂
    exact ⟨he₁, he₂⟩
  have hUpper : μ (h '' S) ≤ ENNReal.ofReal a * μ S := by
    rw [← hArea, ← setLIntegral_const]
    exact setLIntegral_mono' hS fun x hx => ENNReal.ofReal_le_ofReal (hJac x hx).2
  have hLower : ENNReal.ofReal a⁻¹ * μ S ≤ μ (h '' S) := by
    rw [← hArea, ← setLIntegral_const]
    exact setLIntegral_mono' hS fun x hx => ENNReal.ofReal_le_ofReal (hJac x hx).1
  have hOne : ENNReal.ofReal a * ENNReal.ofReal a⁻¹ = 1 := by
    rw [← ENNReal.ofReal_mul ha.le, mul_inv_cancel₀ ha.ne', ENNReal.ofReal_one]
  refine ⟨?_, hUpper⟩
  calc
    μ S = ENNReal.ofReal a * (ENNReal.ofReal a⁻¹ * μ S) := by rw [← mul_assoc, hOne, one_mul]
    _ ≤ ENNReal.ofReal a * μ (h '' S) := mul_le_mul_right hLower _

/-- A holonomy defined by matching terminal labels has the volume comparison
given by the difference of the two projected log Jacobians. -/
theorem approxMul_holonomy_of_projected_log_det_bounds [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [IsAddHaarMeasure μ] {S : Set E} (hS : MeasurableSet S)
    {p₁ p₂ h : E → E} {D₁ D₂ Dh : E → (E →L[ℝ] E)}
    (hP₁ : ∀ x ∈ S, HasFDerivAt p₁ (D₁ x) x)
    (hP₂ : ∀ x ∈ S, HasFDerivAt p₂ (D₂ x) (h x))
    (hh : ∀ x ∈ S, HasFDerivAt h (Dh x) x) (hinj : InjOn h S)
    (hlabel : ∀ x ∈ S, p₂ ∘ h =ᶠ[𝓝 x] p₁)
    (hD₁ : ∀ x ∈ S, LinearMap.det (D₁ x : E →ₗ[ℝ] E) ≠ 0)
    (hD₂ : ∀ x ∈ S, LinearMap.det (D₂ x : E →ₗ[ℝ] E) ≠ 0)
    {a : ℝ} (ha : 0 < a)
    (hRatio : ∀ x ∈ S, |Real.log (|LinearMap.det (D₁ x : E →ₗ[ℝ] E)|) -
      Real.log (|LinearMap.det (D₂ x : E →ₗ[ℝ] E)|)| ≤ Real.log a) :
    ApproxMul a (μ S) (μ (h '' S)) := by
  apply approxMul_addHaar_image_of_log_det_bounds μ hS
    (fun x hx => (hh x hx).hasFDerivWithinAt) hinj ha
  · intro x hx
    apply abs_ne_zero.mp
    rw [abs_det_holonomy_eq_ratio (hP₁ x hx) (hP₂ x hx) (hh x hx) (hlabel x hx) (hD₂ x hx)]
    exact div_ne_zero (abs_ne_zero.mpr (hD₁ x hx)) (abs_ne_zero.mpr (hD₂ x hx))
  · intro x hx
    rw [log_abs_det_holonomy_eq_sub (hP₁ x hx) (hP₂ x hx) (hh x hx) (hlabel x hx)
      (hD₁ x hx) (hD₂ x hx)]
    exact hRatio x hx

/-- Reading both transversals in the unstable coordinate, the terminal vertical
foliation preserves Lebesgue measure exactly. -/
theorem holonomyJacClose_of_vertical {du ds : ℕ} {𝓛 : Set (Set (Coord du ds))}
    {ε : ℝ} {c : Coord du ds} {ξ : ℝ} {η₁ η₂ : Eu du → Eu ds} (hε : 0 ≤ ε)
    (hVert : ∀ L ∈ 𝓛, ∀ p ∈ L, ∀ q ∈ L, p.1 = q.1) :
    HolonomyJacClose 𝓛 ε c ξ η₁ η₂ := by
  intro D hD hDsub hReach
  let D' : Set (Eu du) := {a' | a' ∈ chartCube c.1 ξ ∧
    ∃ a ∈ D, ∃ L ∈ 𝓛, (a, η₁ a) ∈ L ∧ (a', η₂ a') ∈ L}
  have hEq : D' = D := by
    ext a'
    constructor
    · rintro ⟨_, a, ha, L, hL, h₁, h₂⟩
      have h : a = a' := hVert L hL (a, η₁ a) h₁ (a', η₂ a') h₂
      exact h ▸ ha
    · intro ha'
      obtain ⟨L, hL, h₁, b, _, h₂⟩ := hReach a' ha'
      have h := hVert L hL (a', η₁ a') h₁ (b, η₂ b) h₂
      have heq : a' = b := h
      exact ⟨hDsub ha', a', ha', L, hL, h₁, heq.symm ▸ h₂⟩
  change ApproxMul (1 + ε) (volume D) (volume D')
  rw [hEq]
  have hOne : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (1 + ε) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right hε)
  constructor <;> simpa only [one_mul] using mul_le_mul_left hOne (volume D)

theorem holonomyJacBound_of_vertical {du ds : ℕ} {𝓛 : Set (Set (Coord du ds))}
    {γ A ε : ℝ} {c : Coord du ds} {ξ r : ℝ} (hε : 0 ≤ ε)
    (hVert : ∀ L ∈ 𝓛, ∀ p ∈ L, ∀ q ∈ L, p.1 = q.1) :
    HolonomyJacBound 𝓛 γ A ε c ξ r :=
  fun _ _ _ _ _ _ _ => holonomyJacClose_of_vertical hε hVert

end RenormalisationCLT.Pesin.Maldonado
