import RenormalisationCLT.Pesin.Maldonado.Proofs.UnstableHolonomyAffineBases
import RenormalisationCLT.Pesin.Maldonado.Proofs.UnstableHolonomyTransverseHolder
import RenormalisationCLT.Pesin.Maldonado.ChartIteration

/-! The model graphs for all parallel reference-box transversals. -/

open Set MeasureTheory
open scoped ContDiff NNReal

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado

variable {M : Type*} [MetricSpace M] [MeasurableSpace M]
  {T : M ≃ₜ M} {μ : Measure M} {lam δ : ℝ} {du ds : ℕ}
  (C : LyapunovCharts T μ lam δ du ds)

/-- The graphs of all backward pullbacks are smooth, uniformly transverse,
and satisfy the weighted Hölder estimate. The foliation is indexed by
the horizontal label of the common affine change of coordinates. -/
theorem exists_backward_graphs_of_parallel_affine_sections
    {β : ℝ} (hβ : β ∈ Ioc 0 1) (hlam : 0 < lam) :
    ∃ δ₀ > 0, ∀ δ ∈ Ioo 0 δ₀, ∀ (C : LyapunovCharts T μ lam δ du ds),
      HasFullHolderCharts C.toLocalLyapunovCharts β →
      ∃ H ≥ (0 : ℝ), ∀ (A : Coord du ds →L[ℝ] Coord du ds) (v : Coord du ds) {η : ℝ≥0},
        ‖A - ContinuousLinearMap.id ℝ (Coord du ds)‖ ≤ (η : ℝ) → (η : ℝ) ≤ 1 / 2 →
        2 * δ / (1 - Real.exp (-lam + Real.sqrt δ)) + 2 * (η : ℝ) ≤ 1 →
        ∃ F : CSGraphFoliation du ds,
          (∀ y, F.leaf y = {p | (A p + v).1 = (A y + v).1}) ∧
          (∀ y b c, fderiv ℝ (F.Φ y) b = fderiv ℝ (F.Φ y) c) ∧
          (∀ x ∈ C.reg, ∀ n y, ∃ g : Eu ds → Eu du,
            ContDiff ℝ 1 g ∧ LipschitzWith 1 g ∧ (∀ b, ‖fderiv ℝ g b‖ ≤ 1) ∧
            (∀ b c, ‖fderiv ℝ g b - fderiv ℝ g c‖ ≤ H * (C.rad x)⁻¹ * ‖b - c‖ ^ β) ∧
            C.fakeLeaf x n F y = {p | p.1 = g p.2}) := by
  obtain ⟨δ₀, hδ₀, hHolder⟩ := exists_fakeLeaf_holder_with_inverse_radius
    (T := T) (μ := μ) (du := du) (ds := ds) hβ hlam
  refine ⟨δ₀, hδ₀, fun δ hδ C hFull => ?_⟩
  obtain ⟨H, hH, hH'⟩ := hHolder δ hδ C hFull
  refine ⟨H, hH, fun A v η hA hη hSum => ?_⟩
  obtain ⟨F, hF, hSlope, hParallel⟩ := exists_csGraphFoliation_of_affine_transition A v hA hη
  refine ⟨F, hF, hParallel, fun x hx n y => ?_⟩
  obtain ⟨g, hg, hD, hGH, hEq⟩ := hH' F (2 * (η : ℝ)) (mul_nonneg (by norm_num) η.coe_nonneg)
    hSum hSlope hParallel x hx n y
  refine ⟨g, hg, ?_, hD, hGH, hEq⟩
  apply lipschitzWith_of_nnNorm_fderiv_le (hg.differentiable one_ne_zero)
  exact fun z => NNReal.coe_le_coe.mp (show ‖fderiv ℝ g z‖ ≤ 1 from hD z)

/-- Reading the full graph after (n) steps at a terminal anchor is
equivalent to matching that anchor's horizontal affine label. -/
theorem fakeLeaf_eq_affine_label_preimage
    {F : CSGraphFoliation du ds} (A : Coord du ds →L[ℝ] Coord du ds) (v : Coord du ds)
    (hF : ∀ y, F.leaf y = {p | (A p + v).1 = (A y + v).1})
    (w : M) (n : ℕ) (y : Coord du ds) :
    C.fakeLeaf ((⇑T.symm)^[n] w) n F (C.bwd w n y) =
      {q | (A (C.fwd ((⇑T.symm)^[n] w) n q) + v).1 = (A y + v).1} := by
  unfold LyapunovCharts.fakeLeaf
  rw [C.fwd_bwd, hF y]
  rfl

end RenormalisationCLT.Pesin.Maldonado
