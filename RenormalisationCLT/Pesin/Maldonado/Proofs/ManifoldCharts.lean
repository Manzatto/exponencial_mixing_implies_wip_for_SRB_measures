import RenormalisationCLT.Pesin.Maldonado.Proofs.ChartConstruction
import RenormalisationCLT.Pesin.Charts.CoherentFrames
import RenormalisationCLT.Pesin.Charts.ManifoldLinearData

/-! Construction of the Lyapunov charts on a compact Riemannian manifold. -/

open Bundle Set MeasureTheory
open scoped ContDiff Manifold NNReal Matrix.Norms.L2Operator

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado

open PesinCharts

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M]

set_option maxHeartbeats 700000 in
set_option synthInstance.maxHeartbeats 100000 in
/-- Existence of Lyapunov charts with quantitative chart transitions.
The ordinary atlas can be chosen with thin boundary bands. This permits using
affine changes of coordinates when comparing nearby regular points. -/
theorem exists_affineLyapunovCharts_of_smallestPositiveExponent_with_uniform_K {β : ℝ}
    (T : C1PlusHolderDiffeo I M β) (μ : Measure M) [IsProbabilityMeasure μ]
    (hμ : MeasurePreserving T μ μ) (herg : Ergodic T μ) (lam : ℝ)
    (hlam : IsSmallestPositiveExponent I T μ lam) :
    ∃ du ds : ℕ, 0 < du ∧ du + ds = Module.finrank ℝ E ∧
      ∃ K₀ ≥ (1 : ℝ), ∃ δ₀ > 0, ∀ δ ∈ Ioo 0 δ₀,
        ∃ C' : LyapunovCharts T.toHomeomorph μ lam δ du ds,
          HasAffineCharts (I := I) C' ∧ HasFullHolderCharts C'.toLocalLyapunovCharts β ∧
            HasCoherentAffineCharts (I := I) C' ∧ HasCollaredAffineCharts (I := I) C' ∧ C'.K ≤ K₀ := by
  classical
  let : Nonempty M := nonempty_of_isProbabilityMeasure μ
  obtain ⟨C⟩ := exists_collaredTangentAtlas I μ
  let Df := T.toDiffeomorph
  obtain ⟨J, G, hG, hA, du, ds, hdu, hSum, hData⟩ :=
    exists_manifold_lyapunov_linearData C.coordinates Df μ herg hlam
  obtain ⟨Lf, hLf⟩ := Manifold.exists_lipschitzWith_of_contMDiff Df Df.contMDiff
  obtain ⟨Lb, hLb⟩ := Manifold.exists_lipschitzWith_of_contMDiff Df.symm Df.symm.contMDiff
  let L := max 1 (max Lf Lb)
  have hL : 1 ≤ L := le_max_left _ _
  have hLipF : LipschitzWith L T := hLf.weaken ((le_max_left _ _).trans (le_max_right _ _))
  have hLipB : LipschitzWith L T.toDiffeomorph.symm := hLb.weaken ((le_max_right _ _).trans (le_max_right _ _))
  let c := Real.log (2 * G * (((L : ℝ) * Real.exp 1) ^ β))
  have hLr : 1 ≤ (L : ℝ) := by exact_mod_cast hL
  have hbase : 1 ≤ ((L : ℝ) * Real.exp 1) ^ β := Real.one_le_rpow
    (one_le_mul_of_one_le_of_one_le hLr (Real.one_le_exp_iff.mpr zero_le_one)) T.β_pos.le
  have hc : 0 < c := Real.log_pos (by
    have h := one_le_mul_of_one_le_of_one_le hG hbase
    nlinarith only [h])
  let α₀ := min ((lam / 2) * (β / (2 * (c + 2)))) (β / 2)
  have hl : 0 < lam := hlam.1
  have hα₀ : 0 < α₀ := by
    have := T.β_pos
    dsimp [α₀]
    positivity
  have hα₁ : α₀ ≤ 1 := (min_le_right _ _).trans (by linarith [T.β_le_one])
  let d := Module.finrank ℝ E
  let m := ((d : ℝ) + 4) / α₀
  have hm : 1 ≤ m := by
    apply (le_div_iff₀ hα₀).mpr
    linarith [Nat.cast_nonneg (α := ℝ) d]
  have hm₀ : 0 < m := zero_lt_one.trans_le hm
  let G₁ := Real.sqrt 2 * Real.sqrt (G ^ 2 + Real.exp (2 * lam) + Real.exp 2)
  let G₂ := Real.sqrt 2 * Real.sqrt (1 + G ^ 2 + 1)
  let W := 1 + G₁ + G₂
  have hG₁ : 0 ≤ G₁ := by positivity
  have hG₂ : 0 ≤ G₂ := by positivity
  have hW₁ : 1 ≤ W := by dsimp [W]; linarith
  have hW : 0 ≤ W := zero_le_one.trans hW₁
  refine ⟨du, ds, hdu, hSum, W, hW₁, 1, one_pos, ?_⟩
  intro δ hδ
  let ε := min (min (lam / 12) (δ * β / 8)) (δ / (2 * m))
  have hε : 0 < ε := by
    dsimp [ε]
    have := hδ.1
    have := T.β_pos
    positivity
  have hEpsLam : ε ≤ lam / 12 := (min_le_left _ _).trans (min_le_left _ _)
  have hEpsDβ : ε ≤ δ * β / 8 := (min_le_left _ _).trans (min_le_right _ _)
  have hεm : ε ≤ δ / (2 * m) := min_le_right _ _
  have hεδ : ε ≤ δ := by
    nlinarith only [hEpsDβ, mul_le_mul_of_nonneg_left T.β_le_one hδ.1.le, hδ.1]
  have hε₁ : ε ≤ 1 := hεδ.trans hδ.2.le
  have hgap : 3 * ε < lam := by linarith
  have hSlow : ε / (β / 2) ≤ δ := (div_le_iff₀ (by have := T.β_pos; positivity)).mpr (by
    nlinarith only [hEpsDβ, mul_pos hδ.1 T.β_pos])
  have hSlow' : ε * m ≤ δ := by
    have h := (le_div_iff₀ (show 0 < 2 * m by positivity)).mp hεm
    nlinarith only [h, hδ.1]
  have hmα : (d : ℝ) + 4 ≤ m * min ((lam - 3 * ε) * (β / (2 * (c + 2 * ε)))) (β / 2) := by
    have hden : 0 < 2 * (c + 2 * ε) := by positivity
    have hRatio : β / (2 * (c + 2)) ≤ β / (2 * (c + 2 * ε)) :=
      div_le_div_of_nonneg_left T.β_pos.le hden (by linarith)
    have hprod : (lam / 2) * (β / (2 * (c + 2))) ≤
        (lam - 3 * ε) * (β / (2 * (c + 2 * ε))) :=
      mul_le_mul (by linarith) hRatio (div_nonneg T.β_pos.le (by positivity)) (by linarith)
    have hmin : α₀ ≤ min ((lam - 3 * ε) * (β / (2 * (c + 2 * ε)))) (β / 2) :=
      min_le_min hprod le_rfl
    have hh := mul_le_mul_of_nonneg_left hmin hm₀.le
    have hEq : m * α₀ = (d : ℝ) + 4 := div_mul_cancel₀ _ hα₀.ne'
    rwa [hEq] at hh
  obtain ⟨D⟩ := hData ε hε
  obtain ⟨D', θ, hθ, hθβ, a, ha, hFrame⟩ :=
    exists_coherent_adapted_frames T hμ D hSum hG hε hε₁ hgap L hL hLipF hLipB hA hm hmα
  have hA₁ (x : M) : ‖C.coordinates.matrixDerivative J T x‖ ^ 2 ≤ G ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hA x).1 _
  have hA₂ (x : M) : ‖(C.coordinates.matrixDerivative J T x)⁻¹‖ ^ 2 ≤ G ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hA x).2 _
  have hNorm (x : D'.reg) : ‖(D'.step x : Coord du ds →L[ℝ] Coord du ds)‖ ≤ W := by
    apply (D'.norm_step_le x).trans
    apply le_trans _ (by dsimp [W]; linarith : G₁ ≤ W)
    apply mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
    exact add_le_add (add_le_add (hA₁ x) (Real.exp_le_exp.mpr (by linarith)))
      (Real.exp_le_exp.mpr (by linarith))
  have hNormInv (x : D'.reg) : ‖((D'.step x).symm : Coord du ds →L[ℝ] Coord du ds)‖₊ ≤ W.toNNReal := by
    have h : ‖((D'.step x).symm : Coord du ds →L[ℝ] Coord du ds)‖ ≤ W := by
      apply (D'.norm_step_symm_le x).trans
      apply le_trans _ (by dsimp [W]; linarith : G₂ ≤ W)
      apply mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
      exact add_le_add (add_le_add (Real.exp_le_one_iff.mpr (by linarith)) (hA₂ x))
        (Real.exp_le_one_iff.mpr (by linarith))
    exact_mod_cast h.trans_eq (Real.coe_toNNReal _ hW).symm
  have hWN : 1 ≤ W.toNNReal := by exact_mod_cast hW₁.trans_eq (Real.coe_toNNReal _ hW).symm
  have hStep (x : D'.reg) : ‖(D'.step x : Coord du ds →L[ℝ] Coord du ds)‖ ≤ W.toNNReal := by
    rw [Real.coe_toNNReal _ hW]
    exact hNorm x
  obtain ⟨C', hAffine, hHolder, hCoherent, hCollar, hK⟩ :=
    exists_affineLyapunovCharts_of_holder_frames_with_step_bound D' T.holder T.β_pos T.β_le_one
      hδ.1 hεδ hSlow hSlow' hθ hθβ ha hm₀ W.toNNReal hWN hStep hNormInv hFrame
  exact ⟨C', hAffine, hHolder, hCoherent, hCollar,
    le_of_eq (hK.trans (Real.coe_toNNReal _ hW))⟩

/-- Lyapunov charts with quantitative transitions and ordinary collars. -/
theorem exists_affineLyapunovCharts_of_smallestPositiveExponent_with_collars {β : ℝ}
    (T : C1PlusHolderDiffeo I M β) (μ : Measure M) [IsProbabilityMeasure μ]
    (hμ : MeasurePreserving T μ μ) (herg : Ergodic T μ) (lam : ℝ)
    (hlam : IsSmallestPositiveExponent I T μ lam) :
    ∃ du ds : ℕ, 0 < du ∧ du + ds = Module.finrank ℝ E ∧ ∃ δ₀ > 0, ∀ δ ∈ Ioo 0 δ₀,
      ∃ C' : LyapunovCharts T.toHomeomorph μ lam δ du ds,
        HasAffineCharts (I := I) C' ∧ HasFullHolderCharts C'.toLocalLyapunovCharts β ∧
          HasCoherentAffineCharts (I := I) C' ∧ HasCollaredAffineCharts (I := I) C' := by
  obtain ⟨du, ds, hdu, hds, _, _, δ₀, hδ₀, h⟩ :=
    exists_affineLyapunovCharts_of_smallestPositiveExponent_with_uniform_K T μ hμ herg lam hlam
  refine ⟨du, ds, hdu, hds, δ₀, hδ₀, fun δ hδ => ?_⟩
  obtain ⟨C', ha, hf, hc, hcollar, _⟩ := h δ hδ
  exact ⟨C', ha, hf, hc, hcollar⟩

/-- Existence of Lyapunov charts with coherent affine transitions. -/
theorem exists_affineLyapunovCharts_of_smallestPositiveExponent {β : ℝ}
    (T : C1PlusHolderDiffeo I M β) (μ : Measure M) [IsProbabilityMeasure μ]
    (hμ : MeasurePreserving T μ μ) (herg : Ergodic T μ) (lam : ℝ)
    (hlam : IsSmallestPositiveExponent I T μ lam) :
    ∃ du ds : ℕ, 0 < du ∧ du + ds = Module.finrank ℝ E ∧ ∃ δ₀ > 0, ∀ δ ∈ Ioo 0 δ₀,
      ∃ C' : LyapunovCharts T.toHomeomorph μ lam δ du ds,
        HasAffineCharts (I := I) C' ∧ HasFullHolderCharts C'.toLocalLyapunovCharts β ∧
          HasCoherentAffineCharts (I := I) C' := by
  obtain ⟨du, ds, hdu, hds, δ₀, hδ₀, h⟩ :=
    exists_affineLyapunovCharts_of_smallestPositiveExponent_with_collars T μ hμ herg lam hlam
  refine ⟨du, ds, hdu, hds, δ₀, hδ₀, fun δ hδ => ?_⟩
  obtain ⟨C', ha, hf, hc, _⟩ := h δ hδ
  exact ⟨C', ha, hf, hc⟩

/-- Existence of the Lyapunov charts used by the coupling construction. -/
theorem exists_lyapunovCharts_of_smallestPositiveExponent {β : ℝ}
    (T : C1PlusHolderDiffeo I M β) (μ : Measure M) [IsProbabilityMeasure μ]
    (hμ : MeasurePreserving T μ μ) (herg : Ergodic T μ) (lam : ℝ)
    (hlam : IsSmallestPositiveExponent I T μ lam) :
    ∃ du ds : ℕ, 0 < du ∧ du + ds = Module.finrank ℝ E ∧ ∃ δ₀ > 0, ∀ δ ∈ Ioo 0 δ₀,
      Nonempty (LyapunovCharts T.toHomeomorph μ lam δ du ds) := by
  obtain ⟨du, ds, hdu, hSum, d, hd, h⟩ :=
    exists_affineLyapunovCharts_of_smallestPositiveExponent T μ hμ herg lam hlam
  exact ⟨du, ds, hdu, hSum, d, hd, fun δ hδ => ⟨(h δ hδ).choose⟩⟩

end RenormalisationCLT.Pesin.Maldonado
