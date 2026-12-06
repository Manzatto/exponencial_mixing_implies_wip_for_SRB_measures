import RenormalisationCLT.Pesin.Maldonado.Proofs.LocalCharts
import RenormalisationCLT.Pesin.Maldonado.Proofs.FakeCSProjectedJacobian

/-! The tangent maps of an unstable graph before and after a chart step. -/

open Set Metric MeasureTheory
open scoped ContDiff NNReal

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado.SRBDensityAux

variable {M : Type*} [MetricSpace M] [MeasurableSpace M]
  {T : M ≃ₜ M} {μ : Measure M} {lam δ β : ℝ} {du ds : ℕ}
  (C : LyapunovCharts T μ lam δ du ds)

set_option synthInstance.maxHeartbeats 100000 in
theorem norm_fderiv_fext_le {x : M} (hx : x ∈ C.reg) (hδ : 0 ≤ δ) (p : Coord du ds) :
    ‖fderiv ℝ (C.fext x) p‖ ≤ C.K + δ := by
  let A := C.lin x
  have hs := ((C.contDiff_fext x).differentiable one_ne_zero p).hasFDerivAt
  have hDiff := norm_fderiv_le_of_lipschitz ℝ (x₀ := p) (C.lipschitz_pert x hx)
  change ‖fderiv ℝ ((C.fext x : Coord du ds → Coord du ds) -
    (A : Coord du ds → Coord du ds)) p‖ ≤ ↑δ.toNNReal at hDiff
  rw [(hs.sub A.hasFDerivAt).fderiv, Real.coe_toNNReal _ hδ] at hDiff
  calc
    ‖fderiv ℝ (C.fext x) p‖ ≤ ‖fderiv ℝ (C.fext x) p - A‖ + ‖A‖ := by
      simpa only [sub_add_cancel] using norm_add_le (fderiv ℝ (C.fext x) p - A) A
    _ ≤ δ + C.K := add_le_add hDiff (C.norm_lin_le x hx)
    _ = _ := add_comm _ _

/-- The graph derivative has conorm one. The image derivative has the
expansion conorm of the graph transform, in particular at least one. -/
theorem graphCLM_fext_conorm {x : M} (hx : x ∈ C.reg) (hδ : 0 ≤ δ)
    (hgap : Real.exp δ + δ ≤ Real.exp (lam - δ) - δ)
    {L : Eu du →L[ℝ] Eu ds} (hL : ‖L‖ ≤ 1) (p : Coord du ds) (v : Eu du) :
    ‖v‖ ≤ ‖graphCLM L v‖ ∧ ‖v‖ ≤ ‖(fderiv ℝ (C.fext x) p ∘L graphCLM L) v‖ := by
  have ha : 1 ≤ Real.exp (lam - δ) - δ :=
    ((Real.one_le_exp hδ).trans (le_add_of_nonneg_right hδ)).trans hgap
  have h := fderiv_fwd_cone_lower C hx p 1 L hL hδ hgap v
  have h₁ : C.fwd x 1 = C.fext x := by funext z; rfl
  rw [h₁, pow_one] at h
  exact ⟨norm_fst_le (graphCLM L v),
    ((le_mul_of_one_le_left (norm_nonneg _) ha).trans h.2).trans
      (norm_fst_le (fderiv ℝ (C.fext x) p (v, L v)))⟩

theorem graphCLM_norm_le_one {L : Eu du →L[ℝ] Eu ds} (hL : ‖L‖ ≤ 1) :
    ‖graphCLM L‖ ≤ 1 := by
  rw [show graphCLM L = (ContinuousLinearMap.id ℝ (Eu du)).prod L from rfl,
    ContinuousLinearMap.opNorm_prod]
  exact max_le ContinuousLinearMap.norm_id_le hL

theorem graphCLM_norm_sub_le (L N : Eu du →L[ℝ] Eu ds) :
    ‖graphCLM L - graphCLM N‖ ≤ ‖L - N‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  have h : (graphCLM L - graphCLM N) v = (0, (L - N) v) := by
    exact Prod.ext (sub_self v) rfl
  rw [h, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
  exact (L - N).le_opNorm _

/-- The graph and its one-step image have the same Hölder scale for their
coordinate tangent maps, up to the uniform derivative bound of the step. -/
theorem norm_sub_graphCLM_fext_le (hFull : HasFullHolderCharts C.toLocalLyapunovCharts β)
    (hδ : 0 ≤ δ) :
    ∃ G ≥ (0 : ℝ), ∀ x ∈ C.reg, ∀ p q : Coord du ds, ∀ L N : Eu du →L[ℝ] Eu ds, ‖N‖ ≤ 1 →
      let A := fderiv ℝ (C.fext x) p
      let B := fderiv ℝ (C.fext x) q
      ‖A ∘L graphCLM L - B ∘L graphCLM N‖ ≤
        (C.K + δ) * ‖L - N‖ + G * (C.rad x)⁻¹ * ‖p - q‖ ^ β := by
  obtain ⟨G, hG, hFull⟩ := hFull
  refine ⟨G, hG, ?_⟩
  intro x hx p q L N hN
  dsimp only
  let A := fderiv ℝ (C.fext x) p
  let B := fderiv ℝ (C.fext x) q
  have hA := norm_fderiv_fext_le C hx hδ p
  have hG₁ : ‖A ∘L (graphCLM L - graphCLM N)‖ ≤ (C.K + δ) * ‖L - N‖ := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    exact mul_le_mul hA (graphCLM_norm_sub_le L N) (norm_nonneg _) ((norm_nonneg _).trans hA)
  have hG₂ : ‖(A - B) ∘L graphCLM N‖ ≤ G * (C.rad x)⁻¹ * ‖p - q‖ ^ β := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    exact (mul_le_of_le_one_right (norm_nonneg _) (graphCLM_norm_le_one hN)).trans (hFull x hx p q)
  change ‖A ∘L graphCLM L - B ∘L graphCLM N‖ ≤ _
  rw [show A ∘L graphCLM L - B ∘L graphCLM N =
      A ∘L (graphCLM L - graphCLM N) + (A - B) ∘L graphCLM N by
    rw [ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp]
    abel]
  exact (norm_add_le _ _).trans (add_le_add hG₁ hG₂)

end RenormalisationCLT.Pesin.Maldonado.SRBDensityAux
