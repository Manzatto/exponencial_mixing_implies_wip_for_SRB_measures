import RenormalisationCLT.Pesin.Maldonado.Proofs.UnstableHolonomyTracking
import RenormalisationCLT.Pesin.Maldonado.Proofs.ChartA6

/-! Controlling the inverse graph transform by the actual difference of derivatives. -/

open Set MeasureTheory
open scoped ContDiff

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado

open ChartA

variable {du ds : ℕ}

private def transverseEquation (D : Coord du ds →L[ℝ] Coord du ds) (L : Eu ds →L[ℝ] Eu du) :
    Coord du ds →L[ℝ] Eu du :=
  (ContinuousLinearMap.fst ℝ (Eu du) (Eu ds)).comp D -
    L.comp ((ContinuousLinearMap.snd ℝ (Eu du) (Eu ds)).comp D)

@[simp] private theorem transverseEquation_apply
    (D : Coord du ds →L[ℝ] Coord du ds) (L : Eu ds →L[ℝ] Eu du) (p : Coord du ds) :
    transverseEquation D L p = (D p).1 - L (D p).2 := rfl

private theorem norm_sub_transverseEquation
    (D D' : Coord du ds →L[ℝ] Coord du ds) (L L' : Eu ds →L[ℝ] Eu du)
    (hL : ‖L‖ ≤ 1) (p : Coord du ds) :
    ‖transverseEquation D L p - transverseEquation D' L' p‖ ≤
      2 * ‖D - D'‖ * ‖p‖ + ‖L - L'‖ * ‖(D' p).2‖ := by
  rw [show transverseEquation D L p - transverseEquation D' L' p =
      ((D - D') p).1 - L ((D - D') p).2 - (L - L') (D' p).2 by
    simp only [transverseEquation_apply, sub_apply,
      Prod.fst_sub, Prod.snd_sub, map_sub]
    abel]
  have hD := (D - D').le_opNorm p
  have hFirst := (norm_fst_le ((D - D') p)).trans hD
  have hSecond := (norm_snd_le ((D - D') p)).trans hD
  have hSlope := (L.le_opNorm ((D - D') p).2).trans
    (mul_le_of_le_one_left (norm_nonneg _) hL)
  have hDiff := (L - L').le_opNorm (D' p).2
  exact (norm_sub_le _ _).trans (by linarith [norm_sub_le ((D - D') p).1 (L ((D - D') p).2)])

variable {M : Type*} [MetricSpace M] [MeasurableSpace M]
  {T : M ≃ₜ M} {μ : Measure M} {lam δ : ℝ} (C : LyapunovCharts T μ lam δ du ds)

/-- The inverse transform contracts differences of slope and is Lipschitz in
the initial derivative. Its spatial modulus can therefore use the full
regularity of the local dynamics. -/
theorem exists_inverseGraphTransform_controlled_by_deriv (hlam : 0 < lam) :
    ∃ δ₀ > 0, ∀ δ ∈ Ioo 0 δ₀, ∀ (C : LyapunovCharts T μ lam δ du ds),
      ∀ x ∈ C.reg,
      ∃ Γ : Coord du ds → (Eu ds →L[ℝ] Eu du) → Eu ds →L[ℝ] Eu du,
        (∀ p L, ‖L‖ ≤ 1 → fderiv ℝ (C.fext x) p ⁻¹' graphCS L = graphCS (Γ p L)) ∧
        ∀ p q L L', ‖L‖ ≤ 1 → ‖L'‖ ≤ 1 →
          ‖Γ p L - Γ q L'‖ ≤ Real.exp (-lam + Real.sqrt δ) * ‖L - L'‖ +
            2 * ‖fderiv ℝ (C.fext x) p - fderiv ℝ (C.fext x) q‖ := by
  obtain ⟨δ₁, hδ₁, hΓ⟩ := graph_transform_cs_proof (M := M) lam hlam
  obtain ⟨δ₂, hδ₂, hConstants⟩ := graph_transform_cs_constants hlam
  let q₀ := Real.exp (-lam / 2)
  have hq₀ : q₀ < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  refine ⟨min (min δ₁ δ₂) (min ((lam / 2) ^ 2) ((1 - q₀) / 2)), by positivity, ?_⟩
  intro δ hδ C x hx
  have hLeft := hδ.2.trans_le (min_le_left _ _)
  have hRight := hδ.2.trans_le (min_le_right _ _)
  obtain ⟨Γ, hG, _⟩ := hΓ δ ⟨hδ.1, hLeft.trans_le (min_le_left _ _)⟩ T μ du ds C x hx
  let m := Real.exp (lam - δ) - 2 * δ
  let q := Real.exp (-lam + Real.sqrt δ)
  obtain ⟨hm, _, hTot⟩ := hConstants δ ⟨hδ.1, hLeft.trans_le (min_le_right _ _)⟩
  have hm' : 0 < m := one_pos.trans_le hm
  have hq : q ≤ q₀ := Real.exp_le_exp.mpr (by
    have h := (Real.sqrt_lt' (show 0 < lam / 2 by positivity)).mpr
      (hRight.trans_le (min_le_left _ _))
    linarith)
  have hSlope (p : Coord du ds) (L : Eu ds →L[ℝ] Eu du) (hL : ‖L‖ ≤ 1) : ‖Γ p L‖ ≤ 1 := by
    have h := (hG p L hL).2
    have hδQ := hRight.trans_le (min_le_right _ _)
    have hRate : q * ‖L‖ ≤ q₀ := (mul_le_of_le_one_right (Real.exp_pos _).le hL).trans hq
    have hMin : 2 * δ * min 1 (‖p‖ ^ C.α₂) ≤ 2 * δ :=
      mul_le_of_le_one_right (mul_nonneg (by norm_num) hδ.1.le) (min_le_left _ _)
    linarith
  refine ⟨Γ, fun p L hL => (hG p L hL).1, fun p p' L L' hL hL' => ?_⟩
  let D := fderiv ℝ (C.fext x) p
  let D' := fderiv ℝ (C.fext x) p'
  let A := C.lin x
  have hConorm (v : Eu du) : m * ‖v‖ ≤ ‖transverseEquation D L (v, 0)‖ := by
    have hLin : Real.exp (lam - δ) * ‖v‖ ≤ ‖transverseEquation A L (v, 0)‖ := by
      rw [transverseEquation_apply, C.lin_inl_snd, map_zero, sub_zero]
      exact C.lin_expand x hx v
    have hComp := norm_sub_transverseEquation D A L L hL (v, 0)
    rw [sub_self, norm_zero, zero_mul, add_zero, norm_inl] at hComp
    have hErr := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (fderiv_sub_lin_le_one C hδ.1.le hx p) (by norm_num : 0 ≤ (2 : ℝ)))
      (norm_nonneg v)
    have hTri := norm_le_norm_sub_add (transverseEquation A L (v, 0)) (transverseEquation D L (v, 0))
    rw [norm_sub_rev] at hTri
    change 2 * ‖D - A‖ * ‖v‖ ≤ _ at hErr
    change (Real.exp (lam - δ) - 2 * δ) * ‖v‖ ≤ ‖transverseEquation D L (v, 0)‖
    rw [sub_mul]
    linarith only [hLin, hComp, hErr, hTri]
  have hGraph (b : Eu ds) : transverseEquation D L (Γ p L b, b) = 0 := by
    have h := (hG p L hL).1
    have hg : (Γ p L b, b) ∈ graphCS (Γ p L) := rfl
    rw [← h] at hg
    exact sub_eq_zero.mpr hg
  have hGraph' (b : Eu ds) : transverseEquation D' L' (Γ p' L' b, b) = 0 := by
    have h := (hG p' L' hL').1
    have hg : (Γ p' L' b, b) ∈ graphCS (Γ p' L') := rfl
    rw [← h] at hg
    exact sub_eq_zero.mpr hg
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro b
  let v : Coord du ds := (Γ p' L' b, b)
  have hv : ‖v‖ = ‖b‖ := max_eq_right
    (((Γ p' L').le_opNorm b).trans (mul_le_of_le_one_left (norm_nonneg _) (hSlope p' L' hL')))
  have hStable : ‖(D' v).2‖ ≤ (Real.exp δ + δ) * ‖b‖ := by
    have hL0 : ‖(A v).2‖ ≤ Real.exp δ * ‖b‖ := by
      dsimp [A]
      rw [lin_snd C]
      exact C.lin_contract x hx b
    have hD' := (norm_snd_le ((D' - A) v)).trans
      (((D' - A).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (fderiv_sub_lin_le_one C hδ.1.le hx p') (norm_nonneg _)))
    have hTri := norm_le_norm_sub_add (D' v).2 (A v).2
    change ‖(D' v).2 - (A v).2‖ ≤ δ * ‖v‖ at hD'
    rw [hv] at hD'
    linarith only [hL0, hD', hTri]
  have hRow : transverseEquation D L (Γ p L b - Γ p' L' b, 0) =
      transverseEquation D' L' v - transverseEquation D L v := by
    rw [show ((Γ p L b - Γ p' L' b, 0) : Coord du ds) = (Γ p L b, b) - v by
      dsimp [v]
      rw [sub_self], map_sub, hGraph, show transverseEquation D' L' v = 0 from hGraph' b]
  simp only [sub_apply]
  apply le_of_mul_le_mul_left _ hm'
  have hDiff := norm_sub_transverseEquation D D' L L' hL v
  rw [hv] at hDiff
  calc
    _ ≤ ‖transverseEquation D L (Γ p L b - Γ p' L' b, 0)‖ := hConorm _
    _ = ‖transverseEquation D L v - transverseEquation D' L' v‖ := by rw [hRow, norm_sub_rev]
    _ ≤ 2 * ‖D - D'‖ * ‖b‖ + ‖L - L'‖ * ‖(D' v).2‖ := hDiff
    _ ≤ m * (2 * ‖D - D'‖ * ‖b‖) + (m * q) * (‖L - L'‖ * ‖b‖) := by
      refine add_le_add (le_mul_of_one_le_left (by positivity) hm) ?_
      calc
        _ ≤ ‖L - L'‖ * ((Real.exp δ + δ) * ‖b‖) :=
          mul_le_mul_of_nonneg_left hStable (norm_nonneg _)
        _ = (Real.exp δ + δ) * (‖L - L'‖ * ‖b‖) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hTot (by positivity)
    _ = _ := by ring

end RenormalisationCLT.Pesin.Maldonado
