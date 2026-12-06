import RenormalisationCLT.Pesin.Maldonado.Proofs.GoodBoxesAmbientVolumeBounds
import RenormalisationCLT.Pesin.Maldonado.Proofs.ChartConstruction
import RenormalisationCLT.Pesin.Maldonado.Proofs.UnstableOrbits

/-! Uniform ambient chart volume comparison on compact Pesin blocks. -/

open Set Metric Filter Topology Manifold Bundle MeasureTheory
open scoped Manifold ContDiff ENNReal Topology

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado

open SRBDensityAux PesinUnstable.Charts

variable {P E H M : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P] [FiniteDimensional ℝ P]
  [MeasurableSpace P] [BorelSpace P]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
  {T : M ≃ₘ^1⟮I, I⟯ M} {μ : Measure M} {lam δ : ℝ} {du ds : ℕ}
  {C : LyapunovCharts T.toHomeomorph μ lam δ du ds}

private theorem affineChart_target_subset_ordinary_source {c x : M} (L : Coord du ds ≃L[ℝ] E) :
    (affineChart I c x L).target ⊆ (extChartAt I c).source := by
  intro y hy
  have h := (affineChart I c x L).map_target hy
  rw [← (affineChart I c x L).right_inv hy, affineChart_apply]
  exact (extChartAt I c).map_target ((mem_affineChart_source I).mp h)

/-- A finite family of compact ordinary coordinate domains covers a collar
around every center in a fixed coherent Pesin block. -/
theorem exists_finite_compact_collars_of_coherent (hC : HasCoherentAffineCharts (I := I) C) :
    ∃ τ₀ > 0, ∀ τ ∈ Ioo 0 τ₀, ∃ S : Set M, S.Finite ∧
      ∃ (c : S → M) (K : S → Set M),
        (∀ j, IsCompact (K j) ∧ K j ⊆ (extChartAt I (c j)).source) ∧
        ∀ x ∈ C.pesinSet τ, ∃ j : S, ∃ L : Coord du ds ≃L[ℝ] E,
          C.chart x = affineChart I (c j) x L ∧ ball x (τ ^ 2 / 2) ⊆ K j := by
  classical
  obtain ⟨centre, frame, hChart, τ₀, hτ₀, hCoherent⟩ := hC
  refine ⟨τ₀, hτ₀, fun τ hτ => ?_⟩
  have hτpos := hτ.1
  obtain ⟨S, hS, hFinite, hCover⟩ := finite_approx_of_totallyBounded
    (isCompact_univ.totallyBounded.subset (subset_univ (C.pesinSet τ))) τ hτpos
  let c (z : S) := centre ⟨z, (hS z.2).1⟩
  let K (c : M) : Set M := ⋂ (y : M) (_ : y ∉ (extChartAt I c).source),
    {x | τ ^ 2 / 2 ≤ dist x y}
  have hKC (c : M) : IsCompact (K c) :=
    (isClosed_iInter fun y => isClosed_iInter fun _ =>
      isClosed_le continuous_const (continuous_id.dist continuous_const)).isCompact
  have hKS (c : M) : K c ⊆ (extChartAt I c).source := by
    intro z hz
    by_contra hnot
    have hh := mem_iInter₂.mp hz z hnot
    change τ ^ 2 / 2 ≤ dist z z at hh
    rw [dist_self] at hh
    linarith [sq_pos_of_pos hτpos]
  refine ⟨S, hFinite, c, K ∘ c, fun j => ⟨hKC (c j), hKS (c j)⟩, ?_⟩
  intro x hx
  obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.mp (hCover hx)
  let j : S := ⟨z, hz⟩
  let L := frame ⟨x, hx.1⟩
  have heq : C.chart x = affineChart I (c j) x L := by
    rw [hChart ⟨x, hx.1⟩, hCoherent τ hτ ⟨x, hx.1⟩ ⟨z, (hS hz).1⟩ hx.2 (hS hz).2 (mem_ball.mp hxz)]
  have hBall : ball x (τ ^ 2) ⊆ (extChartAt I (c j)).source := by
    refine (ball_subset_ball (pow_le_pow_left₀ hτpos.le hx.2 2)).trans
      ((ball_rad_sq_subset_chart_image (I := I) C hx.1).trans ?_)
    rintro _ ⟨p, hp, rfl⟩
    have hT := (C.chart x).map_source (C.ball_subset_source x hx.1 hp)
    rw [heq] at hT ⊢
    exact affineChart_target_subset_ordinary_source L hT
  refine ⟨j, L, heq, ?_⟩
  intro y hy
  apply mem_iInter₂.mpr
  intro z hz
  have hxz' : τ ^ 2 ≤ dist x z := le_of_not_gt (fun h => hz (hBall (mem_ball.mpr ((dist_comm z x).trans_lt h))))
  have hy' := mem_ball.mp hy
  have hTri := dist_triangle x y z
  rw [dist_comm x y] at hTri
  change τ ^ 2 / 2 ≤ dist y z
  linarith

/-- The Jacobian of a full-dimensional affine Lyapunov chart has uniformly
small relative oscillation near the origin on a fixed Pesin block. The
constant linear frame may vary with the center. -/
theorem exists_uniform_ambientChart_area_bounds (hC : HasCoherentAffineCharts (I := I) C)
    (L₀ : P ≃L[ℝ] Coord du ds) {η : ℝ} (hη : 0 < η) :
    ∃ τ₀ > 0, ∀ τ ∈ Ioo 0 τ₀, ∃ ε > 0, ∀ x ∈ C.pesinSet τ, ∃ a > 0,
      ∀ p : P, ‖L₀ p‖ < ε → a ≤ plaqueAreaJacobian I (C.chart x ∘ L₀) p ∧
        plaqueAreaJacobian I (C.chart x ∘ L₀) p ≤ (1 + η) * a := by
  classical
  obtain ⟨τ₀, hτ₀, hCollars⟩ := exists_finite_compact_collars_of_coherent hC
  refine ⟨τ₀, hτ₀, fun τ hτ => ?_⟩
  have hτpos := hτ.1
  obtain ⟨S, hFinite, c, K, hK, hCover⟩ := hCollars τ hτ
  choose ρ hρ hWindow using fun j : S => exists_uniform_relative_window (hK j).1
    ((continuousOn_ordinaryChartArea (I := I) (c j)).mono (hK j).2)
    (fun x hx => ordinaryChartArea_pos ((hK j).2 hx)) hη
  let : Finite S := hFinite.to_subtype
  have hAll : ∀ᶠ d : ℝ in 𝓝 0, ∀ z : S, d < ρ z :=
    Filter.eventually_all.mpr fun z => Iio_mem_nhds (hρ z)
  obtain ⟨d₀, hd₀, hdNear⟩ := Metric.mem_nhds_iff.mp hAll
  let d := d₀ / 2
  have hd : 0 < d := half_pos hd₀
  have hdρ : ∀ z : S, d < ρ z := hdNear (by
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos hd]
    exact half_lt_self hd₀)
  let r := min d (τ ^ 2 / 2)
  let ε := min τ (τ * r)
  have hr : 0 < r := lt_min hd (by positivity)
  have hε : 0 < ε := lt_min hτpos (mul_pos hτpos hr)
  refine ⟨ε, hε, ?_⟩
  intro x hx
  obtain ⟨j, L, heq, hJK⟩ := hCover x hx
  let LP := L₀.trans L
  have hInside {y : M} (hy : dist y x < τ ^ 2 / 2) : y ∈ K j := hJK (mem_ball.mpr hy)
  have hxK : x ∈ K j := hInside (by rw [dist_self]; positivity)
  obtain ⟨a, ha, hA⟩ := hWindow j x hxK
  let det := LP.toLinearEquiv.toLinearMap.normDet
  have hDet : 0 < det := by
    refine lt_of_le_of_ne (LinearMap.normDet_nonneg _) (Ne.symm ?_)
    exact (LinearMap.normDet_ne_zero_tfae _).out 2 1 |>.mp (LinearMap.ker_eq_bot.mpr LP.injective)
  refine ⟨a * det, mul_pos ha hDet, ?_⟩
  intro p hp
  let y := C.chart x (L₀ p)
  have hpB : L₀ p ∈ ball 0 (C.rad x) := mem_ball_zero_iff.mpr
    (hp.trans_le ((min_le_left _ _).trans hx.2))
  have hDist := C.dist_chart_le x hx.1 _ hpB 0 (mem_ball_self (C.rad_pos x hx.1))
  rw [C.chart_zero x hx.1, dist_zero_right] at hDist
  have hyDist : dist y x < r := by
    calc
      _ ≤ (C.rad x)⁻¹ * ‖L₀ p‖ := hDist
      _ ≤ τ⁻¹ * ‖L₀ p‖ := mul_le_mul_of_nonneg_right (inv_anti₀ hτpos hx.2) (norm_nonneg _)
      _ < τ⁻¹ * (τ * r) := mul_lt_mul_of_pos_left (hp.trans_le (min_le_right _ _)) (inv_pos.mpr hτpos)
      _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ hτpos.ne', one_mul]
  have hyK : y ∈ K j := hInside (hyDist.trans_le (min_le_right _ _))
  have hyWindow := hA y hyK ((hyDist.trans_le (min_le_left _ _)).trans (hdρ j))
  have hf : (C.chart x ∘ L₀ : P → M) = affineChart I (c j) x LP := by rw [heq]; rfl
  have hpSrc : p ∈ (affineChart I (c j) x LP).source := by
    have h := C.ball_subset_source x hx.1 hpB
    rw [heq] at h
    exact (mem_affineChart_source I).mpr ((mem_affineChart_source I).mp h)
  have hEq : plaqueAreaJacobian I (C.chart x ∘ L₀) p = ordinaryChartArea (I := I) (c j) y * det := by
    rw [hf, affineChart_areaJacobian_eq hpSrc, ← congrFun hf p]
    rfl
  rw [hEq]
  exact ⟨mul_le_mul_of_nonneg_right hyWindow.1 hDet.le, by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hyWindow.2 hDet.le⟩

end RenormalisationCLT.Pesin.Maldonado
