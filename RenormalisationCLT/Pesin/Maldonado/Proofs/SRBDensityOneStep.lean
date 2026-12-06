import RenormalisationCLT.Pesin.Maldonado.Proofs.SRBDensityAffineMetric
import RenormalisationCLT.Pesin.Maldonado.Proofs.SRBDensityCoordinateDerivatives

/-! One-step distortion of Riemannian area in an unstable Lyapunov chart. -/

open Bundle Manifold MeasureTheory Metric Set
open scoped ContDiff Manifold NNReal

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado.SRBDensityAux

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsProbabilityMeasure μ]
  {T : M ≃ₘ^1⟮I, I⟯ M} {lam δ β : ℝ} {du ds : ℕ}
  {C : LyapunovCharts T.toHomeomorph μ lam δ du ds}

/-- The input and transported tangent maps use the same parametrization,
so the difference of their log areas gives the log unstable Jacobian. -/
def chartGraphLogJac (C : LyapunovCharts T.toHomeomorph μ lam δ du ds)
    (x : M) (η : Eu du → Eu ds) (a : Eu du) : ℝ :=
  let p := (a, η a)
  let A := graphCLM (fderiv ℝ η a)
  let B := fderiv ℝ (C.fext x) p ∘L A
  let R₀ := (mfderiv 𝓘(ℝ, Coord du ds) I (C.chart x) p).comp A
  let R₁ := (mfderiv 𝓘(ℝ, Coord du ds) I (C.chart (T x)) (C.fext x p)).comp B
  Real.log R₁.toLinearMap.normDet - Real.log R₀.toLinearMap.normDet

/-- The metric and the slope estimates give the Hölder variation of one
log area ratio. The coefficient has at most two inverse powers of the
Pesin radius. -/
theorem exists_chartGraphLogJac_holder
    (hCollar : HasCollaredAffineCharts (I := I) C)
    (hFull : HasFullHolderCharts C.toLocalLyapunovCharts β) (hδ : 0 ≤ δ)
    (hβ : 0 ≤ β) (hβ₁ : β ≤ 1)
    (hgap : Real.exp δ + δ ≤ Real.exp (lam - δ) - δ)
    {H₀ : ℝ} (hH : 0 ≤ H₀) :
    ∃ K ≥ (0 : ℝ), ∀ x ∈ C.reg, ∀ η : Eu du → Eu ds, ContDiff ℝ 1 η → LipschitzWith 1 η →
      (∀ a b, ‖fderiv ℝ η a - fderiv ℝ η b‖ ≤ H₀ * (C.rad x)⁻¹ * ‖a - b‖ ^ β) →
      ∀ a b, (a, η a) ∈ ball 0 (C.rad x) → (b, η b) ∈ ball 0 (C.rad x) →
      C.fext x (a, η a) ∈ ball 0 (C.rad (T x)) →
      C.fext x (b, η b) ∈ ball 0 (C.rad (T x)) →
      |chartGraphLogJac C x η a - chartGraphLogJac C x η b| ≤
        K * ((C.rad x)⁻¹) ^ 2 * dist a b ^ β := by
  obtain ⟨L, hL, hCompare⟩ := exists_affineChart_logArea_comparison (P := Eu du) hCollar
  obtain ⟨G, hG, hCoord⟩ := norm_sub_graphCLM_fext_le C hFull hδ
  let B : ℝ := C.K + δ
  let k := H₀ + B * H₀ + G
  let c := Real.exp δ
  have hB : 0 ≤ B := add_nonneg (zero_le_one.trans C.one_le_K) hδ
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have hc : 1 ≤ c := Real.one_le_exp hδ
  have hc₀ : 0 ≤ c := zero_le_one.trans hc
  refine ⟨L * (2 + 2 * B + (1 + c) * k), by positivity, ?_⟩
  intro x hx η hη hLip hHold a b hp hq hfp hfq
  let p : Coord du ds := (a, η a)
  let q : Coord du ds := (b, η b)
  let A (y : Eu du) := graphCLM (fderiv ℝ η y)
  let D (y : Eu du) := fderiv ℝ (C.fext x) (y, η y) ∘L A y
  let u := (C.rad x)⁻¹
  let u₁ := (C.rad (T x))⁻¹
  let t := dist a b ^ β
  have hx₁ := (C.apply_mem_reg_iff x).mpr hx
  have hu : 1 ≤ u := by
    change 1 ≤ (C.rad x)⁻¹
    rw [← one_div, le_div_iff₀ (C.rad_pos x hx), one_mul]
    exact C.rad_le_one x
  have hu₀ : 0 ≤ u := zero_le_one.trans hu
  have hu₁ : u₁ ≤ c * u := by
    have hRad : Real.exp (-δ) * C.rad x ≤ C.rad (T x) := C.le_rad_apply x hx
    have h := inv_anti₀ (mul_pos (Real.exp_pos _) (C.rad_pos x hx)) hRad
    simpa only [u₁, u, c, mul_inv, ← Real.exp_neg, neg_neg] using h
  have ht : 0 ≤ t := Real.rpow_nonneg dist_nonneg _
  have hPQ : dist p q = dist a b := by
    rw [Prod.dist_eq, max_eq_left]
    simpa [p, q] using hLip.dist_le_mul a b
  have hDist : dist (C.fext x p) (C.fext x q) ≤ B * dist a b := by
    rw [← hPQ]
    have hlip := (C.lipschitz_pert x hx).dist_le_mul p q
    simp only [Real.coe_toNNReal _ hδ, dist_eq_norm] at hlip
    rw [dist_eq_norm, dist_eq_norm]
    calc
      _ ≤ ‖C.fext x p - C.lin x p - (C.fext x q - C.lin x q)‖ + ‖C.lin x (p - q)‖ := by
        rw [map_sub]
        convert norm_add_le _ _ using 1
        abel
      _ ≤ δ * ‖p - q‖ + (C.K : ℝ) * ‖p - q‖ := add_le_add hlip
        (((C.lin x).le_opNorm _).trans (mul_le_mul_of_nonneg_right (C.norm_lin_le x hx) (norm_nonneg _)))
      _ = _ := by dsimp [B]; ring
  have hSlope (y : Eu du) : ‖fderiv ℝ η y‖ ≤ 1 := by
    exact_mod_cast norm_fderiv_le_of_lipschitz ℝ (x₀ := y) hLip
  have hLower (y : Eu du) (v : Eu du) : ‖v‖ ≤ ‖A y v‖ ∧ ‖v‖ ≤ ‖D y v‖ :=
    graphCLM_fext_conorm C hx hδ hgap (hSlope y) (y, η y) v
  have hHt : ‖fderiv ℝ η a - fderiv ℝ η b‖ ≤ H₀ * u * t := by
    change ‖fderiv ℝ η a - fderiv ℝ η b‖ ≤ H₀ * (C.rad x)⁻¹ * dist a b ^ β
    rw [dist_eq_norm]
    exact hHold a b
  have hA : ‖A a - A b‖ ≤ H₀ * u * t := (graphCLM_norm_sub_le _ _).trans hHt
  have hD : ‖D a - D b‖ ≤ (B * H₀ + G) * u * t := by
    have h := hCoord x hx p q (fderiv ℝ η a) (fderiv ℝ η b) (hSlope b)
    dsimp only at h
    change ‖D a - D b‖ ≤ _ at h
    rw [(dist_eq_norm p q).symm.trans hPQ] at h
    refine h.trans ?_
    change B * ‖fderiv ℝ η a - fderiv ℝ η b‖ + G * u * t ≤ _
    calc
      _ ≤ B * (H₀ * u * t) + G * u * t :=
        add_le_add_left (mul_le_mul_of_nonneg_left hHt hB) _
      _ = _ := by ring
  have hSmall : dist a b ≤ 2 * t := by
    by_cases hd : dist a b ≤ 1
    · have h' : dist a b ≤ t := by
        rcases eq_or_lt_of_le (dist_nonneg : 0 ≤ dist a b) with hz | hz
        · rw [← hz]
          exact ht
        · calc
            dist a b = dist a b ^ (1 : ℝ) := (Real.rpow_one _).symm
            _ ≤ t := Real.rpow_le_rpow_of_exponent_ge hz hd hβ₁
      linarith
    · have h' : 1 ≤ t := Real.one_le_rpow (by linarith) hβ
      have hr := C.rad_le_one x
      have hd₀ := dist_triangle p (0 : Coord du ds) q
      have h1 := mem_ball.mp hp
      have h2 := mem_ball.mp hq
      rw [hPQ, dist_comm (0 : Coord du ds) q] at hd₀
      linarith
  have hIn := hCompare x hx p hp q hq (A a) (A b) 1 one_pos
    (fun v => by simpa using (hLower a v).1) (fun v => by simpa using (hLower b v).1)
  have hOut := hCompare (T x) hx₁ (C.fext x p) hfp (C.fext x q) hfq (D a) (D b) 1 one_pos
    (fun v => by simpa using (hLower a v).2) (fun v => by simpa using (hLower b v).2)
  dsimp only at hIn hOut
  rw [div_one, hPQ] at hIn
  rw [div_one] at hOut
  change |(_ - _) - (_ - _)| ≤ _
  rw [show ∀ a₁ a₂ b₁ b₂ : ℝ, (a₁ - a₂) - (b₁ - b₂) = (a₁ - b₁) - (a₂ - b₂) from
    fun _ _ _ _ => by ring]
  refine (abs_sub _ _).trans ((add_le_add hOut hIn).trans ?_)
  have hk₁ : H₀ ≤ k := by dsimp [k]; linarith only [hG, mul_nonneg hB hH]
  have hk₂ : B * H₀ + G ≤ k := by dsimp [k]; linarith only [hH]
  have hA' := hA.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk₁ hu₀) ht)
  have hD' := hD.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk₂ hu₀) ht)
  have hu₂ : t ≤ u ^ 2 * t := le_mul_of_one_le_left ht (one_le_pow₀ hu)
  have hIn' : dist a b + u * ‖A a - A b‖ ≤ 2 * (u ^ 2 * t) + u * (k * u * t) :=
    add_le_add (hSmall.trans (mul_le_mul_of_nonneg_left hu₂ (by norm_num)))
      (mul_le_mul_of_nonneg_left hA' hu₀)
  have hOut' : dist (C.fext x p) (C.fext x q) + u₁ * ‖D a - D b‖ ≤
      B * (2 * (u ^ 2 * t)) + c * u * (k * u * t) :=
    add_le_add (hDist.trans (mul_le_mul_of_nonneg_left
      (hSmall.trans (mul_le_mul_of_nonneg_left hu₂ (by norm_num))) hB))
      (mul_le_mul hu₁ hD' (norm_nonneg _) (mul_nonneg hc₀ hu₀))
  change L * (dist (C.fext x p) (C.fext x q) + u₁ * ‖D a - D b‖) +
    L * (dist a b + u * ‖A a - A b‖) ≤ _
  calc
    _ ≤ L * (B * (2 * (u ^ 2 * t)) + c * u * (k * u * t)) +
        L * (2 * (u ^ 2 * t) + u * (k * u * t)) :=
      add_le_add (mul_le_mul_of_nonneg_left hOut' hL) (mul_le_mul_of_nonneg_left hIn' hL)
    _ = _ := by change _ = L * (2 + 2 * B + (1 + c) * k) * u ^ 2 * t; ring

end RenormalisationCLT.Pesin.Maldonado.SRBDensityAux
