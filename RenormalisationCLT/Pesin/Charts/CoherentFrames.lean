import RenormalisationCLT.Pesin.Charts.RegularBlockBounds
import RenormalisationCLT.Pesin.Charts.TemperedPivots
import RenormalisationCLT.Pesin.Charts.HolderPivotFrames
import RenormalisationCLT.Pesin.Charts.PivotScale
import RenormalisationCLT.Pesin.Charts.AdaptedRepresentatives

/-! Selecting Hölder-compatible bases for the adapted Lyapunov charts. -/

open Set Bundle MeasureTheory
open scoped Matrix.Norms.L2Operator Manifold ContDiff

noncomputable section

namespace RenormalisationCLT.PesinCharts

open Pesin

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ] {d du ds : ℕ}
  {C : CollaredTangentAtlas I μ} {J : E ≃L[ℝ] EuclideanSpace ℝ (Fin d)}
  {β lam ε : ℝ} (T : C1PlusHolderDiffeo I M β)

local notation "S" => T.toHomeomorph.toMeasurableEquiv
local notation "A" => C.coordinates.matrixDerivative J T
private abbrev Eu (d : ℕ) := EuclideanSpace ℝ (Fin d)

set_option maxHeartbeats 650000 in
set_option synthInstance.maxHeartbeats 100000 in
/-- Adapted bases can be chosen so that sufficiently close points in a regular
block use the same ordinary chart and have Hölder-close affine frames. The
needed distance scale is a fixed inverse power of the block comparison. -/
theorem exists_coherent_adapted_frames (hμ : MeasurePreserving T μ μ)
    (D : LyapunovLinearData S μ A lam ε du ds) (hd : du + ds = d)
    {G : ℝ} (hG : 1 ≤ G) (hε : 0 < ε) (hε₁ : ε ≤ 1) (hgap : 3 * ε < lam)
    (Lip : NNReal) (hLip : 1 ≤ Lip) (hLipF : LipschitzWith Lip T)
    (hLipB : LipschitzWith Lip T.toDiffeomorph.symm)
    (hA : ∀ x, ‖A x‖ ≤ G ∧ ‖(A x)⁻¹‖ ≤ G) {m : ℝ} (hm : 1 ≤ m)
    (hmα : let c := Real.log (2 * G * (((Lip : ℝ) * Real.exp 1) ^ β))
      let α := min ((lam - 3 * ε) * (β / (2 * (c + 2 * ε)))) (β / 2)
      (d : ℝ) + 4 ≤ m * α) :
    ∃ D' : LyapunovLinearData S μ A lam ε du ds, ∃ θ > 0, θ ≤ β / 2 ∧ ∃ a > 0,
      ∀ L ≥ (1 : ℝ), ∃ B ≥ (0 : ℝ), ∀ x y : D'.reg,
        D'.K x ≤ L → D'.K y ≤ L → dist (x : M) y < a * L ^ (-m) →
        C.pick x = C.pick y ∧
        ‖(frameInChart D' x : (Eu du × Eu ds) →L[ℝ] E) -
          (frameInChart D' y : (Eu du × Eu ds) →L[ℝ] E)‖ ≤ B * dist (x : M) y ^ θ := by
  classical
  let c := Real.log (2 * G * (((Lip : ℝ) * Real.exp 1) ^ β))
  let α := min ((lam - 3 * ε) * (β / (2 * (c + 2 * ε)))) (β / 2)
  have hdet := C.coordinates.matrixDerivative_det_ne_zero J T.toDiffeomorph
  obtain ⟨D₀, _, hClear, hα, hαβ, θ, hθ, hθα, B₀, hB₀, hBlocks⟩ :=
    exists_linearData_with_holder_blocks T hμ D hG hε hε₁ hgap Lip hLip hLipF hLipB hA
  obtain ⟨pick, R, K, hPivot, hR, hμR, hRT, hKm, hK, hKT, hKS, hStable⟩ :=
    exists_tempered_pivot_selection S hμ D₀.measurable_projection hε
  let U := D₀.reg ∩ R
  have hUm : MeasurableSet U := D₀.measurableSet_reg.inter hR
  have hμU : μ Uᶜ = 0 := by
    rw [show Uᶜ = D₀.regᶜ ∪ Rᶜ from compl_inter _ _, measure_union_null D₀.measure_reg_compl hμR]
  have hUT (x : M) : S x ∈ U ↔ x ∈ U := and_congr (D₀.apply_mem_reg_iff x) (hRT x)
  let K' (x : M) := max (D₀.K x) (K x)
  have hK' {x y : M} (h₁ : D₀.K y ≤ Real.exp ε * D₀.K x) (h₂ : K y ≤ Real.exp ε * K x) :
      K' y ≤ Real.exp ε * K' x :=
    max_le (h₁.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (Real.exp_pos _).le))
      (h₂.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (Real.exp_pos _).le))
  let D₁ := D₀.restrict U inter_subset_left hUm hμU hUT K' (D₀.measurable_K.max hKm)
    (fun _ => le_max_left _ _) (fun x => hK' (D₀.K_apply_le x) (hKT x))
    (fun x => hK' (D₀.K_symm_apply_le x) (hKS x))
  let p₀ := (1 / 2 : ℝ) ^ d / 4
  have hp₀ : 0 < p₀ := by positivity
  let projB (L : ℝ) :=
    let r := Real.sqrt 2 * L
    2 * r ^ 3 * Real.exp (lam - 3 * ε) + 2 * r ^ 2 * (B₀ + 2 * L ^ β)
  have hProjB (L : ℝ) (hL : 1 ≤ L) : 0 ≤ projB L := by
    have := zero_le_one.trans hL
    dsimp [projB]
    positivity
  have hB₁ (L : ℝ) (hL : 1 ≤ L) :
      ∃ B₁ ≥ (0 : ℝ), ∃ B₂ ≥ (0 : ℝ), ∀ x ∈ D₁.reg, D₁.K x ≤ L →
        ∀ y ∈ D₁.reg, D₁.K y ≤ L → dist x y ≤ 1 →
        ‖D₁.projection x - D₁.projection y‖ ≤ B₁ * dist x y ^ α ∧
          ‖lyapGram A D₁.projection S lam ε x - lyapGram A D₁.projection S lam ε y‖ ≤
            B₂ * dist x y ^ θ := by
    obtain ⟨B₂, hB₂, hBound⟩ := hBlocks L hL
    exact ⟨projB L, hProjB L hL, B₂, hB₂, fun x hx hxL y hy hyL hxy =>
      hBound x hx.1 ((le_max_left _ _).trans hxL) y hy.1 ((le_max_left _ _).trans hyL) hxy⟩
  obtain ⟨D', hDR, hDK, hDP, hFrame⟩ :=
    exists_holder_frames_on_same_pivot D₁ hdet hε hd pick hp₀ hθ hθα
      (fun x _ => (hPivot x).le) hB₁
  let PConst := 2 * Real.sqrt 2 ^ 3 * Real.exp (lam - 3 * ε) + 2 * Real.sqrt 2 ^ 2 * (B₀ + 2)
  let CPoly := (d.factorial * d * (3 : ℝ) ^ d) * PConst
  have hPConst : 0 ≤ PConst := by positivity
  have hCPoly : 0 ≤ CPoly := by positivity
  obtain ⟨a, ha, ha₁, hScale⟩ :=
    exists_pivot_scale (C := CPoly) hCPoly hα hm (k := (d : ℝ) + 3) (by
      change (d : ℝ) + 4 ≤ m * α at hmα
      linarith)
  have hθ₀ : θ ≤ β / 2 := hθα.trans (min_le_right _ _)
  refine ⟨D', θ, hθ, hθ₀, a, ha, ?_⟩
  intro L hL
  obtain ⟨B, hB, hF⟩ := hFrame L hL
  let V := ‖(J.symm : Eu d →L[ℝ] E)‖
  refine ⟨V * B, by positivity, ?_⟩
  intro x y hxL hyL hxy
  have hxreg : (x : M) ∈ D₁.reg := hDR ▸ x.property
  have hyreg : (y : M) ∈ D₁.reg := hDR ▸ y.property
  have hxU : (x : M) ∈ U := hxreg
  have hyU : (y : M) ∈ U := hyreg
  have hxK : D₁.K x ≤ L := by rw [← hDK]; exact hxL
  have hyK : D₁.K y ≤ L := by rw [← hDK]; exact hyL
  have hD₀x : D₀.K x ≤ L := (le_max_left _ _).trans (show K' x ≤ L from hxK)
  have hD₀y : D₀.K y ≤ L := (le_max_left _ _).trans (show K' y ≤ L from hyK)
  have hKx : K x ≤ L := (le_max_right _ _).trans (show K' x ≤ L from hxK)
  have hInvX : L⁻¹ ≤ (K x)⁻¹ := inv_anti₀ (zero_lt_one.trans_le (hK x)) hKx
  have hInvC : L⁻¹ ≤ C.clearance x :=
    (inv_anti₀ (zero_lt_one.trans_le (D₀.one_le_K x)) hD₀x).trans (hClear x hxU.1)
  have hScale' := hScale L hL _ dist_nonneg hxy
  have hdist₁ : dist (x : M) y ≤ 1 := hScale'.1.le.trans (inv_le_one_of_one_le₀ hL)
  have hlabel : C.pick x = C.pick y :=
    (C.pick_eq_of_dist_lt x y (by rw [dist_comm]; exact hScale'.1.trans_le hInvC)).symm
  have hPBound (w : M) (hw : w ∈ D₀.reg) (hwL : D₀.K w ≤ L) : ‖D₀.projection w‖ ≤ 2 * L := by
    have hIn : MapsTo S D₀.reg D₀.reg := fun x hx => (D₀.apply_mem_reg_iff x).mpr hx
    have hOut : MapsTo (S).symm D₀.reg D₀.reg := fun x hx => (D₀.apply_mem_reg_iff _).mp
      (by simpa only [MeasurableEquiv.apply_symm_apply] using hx)
    have h := norm_projected_orbit_le hIn hOut hdet D₀.projection_idem D₀.projection_comm
      D₀.finerLyapEstimates hw (zero_le_one.trans hL) hwL 0
    have hSqrt : Real.sqrt 2 ≤ 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_le_sqrt (by norm_num)
    exact (by simpa using h.1 : ‖D₀.projection w‖ ≤ Real.sqrt 2 * L).trans
      (mul_le_mul_of_nonneg_right hSqrt (zero_le_one.trans hL))
  obtain ⟨_, _, hOrb⟩ := hBlocks L hL
  have hDiff : ‖D₀.projection y - D₀.projection x‖ ≤ projB L * dist (x : M) y ^ α := by
    simpa only [norm_sub_rev] using (hOrb x hxU.1 hD₀x y hyU.1 hD₀y hdist₁).1
  have hL₀ : 0 ≤ L := zero_le_one.trans hL
  have hPoly : (d.factorial * d * (1 + (2 * L)) ^ d) * ‖D₀.projection y - D₀.projection x‖ ≤
      CPoly * L ^ ((d : ℝ) + 3) * dist (x : M) y ^ α := by
    have h₁ : (1 + 2 * L) ^ d ≤ (3 * L) ^ d :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    have h₂ : projB L ≤ PConst * L ^ 3 := projection_holder_constant_le_cubic hL T.β_le_one hB₀
    calc
      _ ≤ (d.factorial * d * (3 * L) ^ d) * ((PConst * L ^ 3) * dist (x : M) y ^ α) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left h₁ (by positivity)) _ (norm_nonneg _) (by positivity)
        exact hDiff.trans (mul_le_mul_of_nonneg_right h₂ (Real.rpow_nonneg dist_nonneg _))
      _ = _ := by
        rw [Real.rpow_add (zero_lt_one.trans_le hL), Real.rpow_natCast, Real.rpow_ofNat, mul_pow]
        dsimp [CPoly]
        ring
  have hPick : pick x = pick y := (hStable x hxU.2 y (2 * L) (by positivity)
    (hPBound x hxU.1 hD₀x) (hPBound y hyU.1 hD₀y) ((hPoly.trans_lt hScale'.2).trans_le hInvX)).symm
  refine ⟨hlabel, ?_⟩
  change ‖(J.symm : Eu d →L[ℝ] E).comp (D'.frame x : (Eu du × Eu ds) →L[ℝ] Eu d) -
    (J.symm : Eu d →L[ℝ] E).comp (D'.frame y : (Eu du × Eu ds) →L[ℝ] Eu d)‖ ≤ _
  rw [← ContinuousLinearMap.comp_sub]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul_of_nonneg_left (hF x y hxL hyL hdist₁ hPick) (norm_nonneg _)).trans_eq (by ring))

end RenormalisationCLT.PesinCharts
