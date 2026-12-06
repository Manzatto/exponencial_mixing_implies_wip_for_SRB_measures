import RenormalisationCLT.Pesin.Maldonado.Proofs.ChartBAffineTransitions
import RenormalisationCLT.Pesin.Maldonado.Proofs.ChartBGraphTransport

/-! Horizontal unstable plaques in the chart of a nearby regular point. -/

open Bundle Set Filter Metric MeasureTheory Topology
open scoped ContDiff Manifold

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [MeasurableSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [hRiem : IsRiemannianManifold I M]
  {T' : M ≃ₘ^1⟮I, I⟯ M} {μ : Measure M} {lam δ : ℝ} {du ds : ℕ}

/-- The source parametrization and affine coordinate change of an unstable
plaque. They allow a derivative in the common chart to follow the orbit. -/
structure UnstablePlaqueInChart (C : LyapunovCharts T'.toHomeomorph μ lam δ du ds)
    (x y : M) (τ : ℝ) (g : Eu du → Eu ds) where
  η : Eu du → Eu ds
  e : Eu du ≃ₜ Eu du
  A : Coord du ds ≃L[ℝ] Coord du ds
  b : Coord du ds
  η_zero : η 0 = 0
  η_smooth : ContDiff ℝ 1 η
  η_lipschitz : LipschitzWith 1 η
  source_graph : C.chartUnstable y = {p | p.2 = η p.1}
  inverse_smooth : ContDiff ℝ 1 (e.symm : Eu du → Eu du)
  inverse_lipschitz : LipschitzWith 2 (e.symm : Eu du → Eu du)
  inverse_small : ∀ a, ‖a‖ < τ / 2 → ‖e.symm a‖ < 5 * τ / 7
  linear_small : ‖(A : Coord du ds →L[ℝ] Coord du ds) -
    ContinuousLinearMap.id ℝ (Coord du ds)‖ ≤ 1 / 8
  chart_eq : ∀ z ∈ (C.chart y).source,
    A z + b ∈ (C.chart x).source ∧ C.chart x (A z + b) = C.chart y z
  graph_eq : ∀ u, A (u, η u) + b = (e u, g (e u))

include hRiem in
/-- In genuine coherent charts, the entire horizontal ball of radius τ/2 is
covered by the interior unstable plaque. The graph is the unique such portion
of the plaque within the outer chart. Its derivatives along each plaque obey
a uniform Hölder bound. The exponent can be chosen before the Pesin block. -/
theorem unstable_plaque_graph_in_chart_uniform_exponent (hlam : 0 < lam) :
    ∃ δ₁ > 0, ∀ δ ∈ Ioo 0 δ₁, ∀ du ds : ℕ,
      ∀ (C : LyapunovCharts T'.toHomeomorph μ lam δ du ds),
      HasCoherentAffineCharts (I := I) C →
      ∃ α > 0, ∃ τ₁ > 0, ∀ τ ∈ Ioo 0 τ₁, ∃ ε K : ℝ, 0 < ε ∧
        ∀ x ∈ C.pesinSet τ, ∀ y ∈ C.pesinSet τ, dist x y < ε →
          ∃ g : Eu du → Eu ds, IsC1Hol α K g ∧
            g ((C.chart x).symm y).1 = ((C.chart x).symm y).2 ∧
            (∀ a, ‖fderiv ℝ g a‖ ≤ K *
              (‖a - ((C.chart x).symm y).1‖ ^ α + dist x y ^ C.α₂)) ∧
            (∀ a : Eu du, ‖a‖ < τ / 2 →
              ((a, g a) : Coord du ds) ∈ ball 0 τ ∧
              C.chart x (a, g a) ∈ C.localUnstable y (Real.exp (-δ) * C.rad y)) ∧
            (∀ p ∈ ball (0 : Coord du ds) (C.rad x), ‖p.1‖ < τ / 2 →
              C.chart x p ∈ C.localUnstable y (C.rad y) → p.2 = g p.1) ∧
            Nonempty (UnstablePlaqueInChart C x y τ g) := by
  obtain ⟨δ₀, hδ₀, hGraph⟩ := unstable_manifold_theorem_proof (M := M) lam hlam
  refine ⟨min δ₀ (1 / 8), lt_min hδ₀ (by norm_num), ?_⟩
  intro δ hδ du ds C hCoherent
  obtain ⟨K, α, hα, hGraphs⟩ := hGraph δ ⟨hδ.1, hδ.2.trans_le (min_le_left _ _)⟩
    T'.toHomeomorph μ du ds C
  obtain ⟨τ₁, hτ₁, hT⟩ := exists_affine_transitions_of_coherent (I := I) hCoherent
  refine ⟨α, hα, τ₁, hτ₁, ?_⟩
  intro τ hτ
  obtain ⟨ε₀, hε₀, B, hB, hTrans⟩ := hT τ hτ
  have hcont : ContinuousAt (fun d : ℝ => B * d ^ C.α₂) 0 :=
    ((Real.continuous_rpow_const C.α₂_pos.le).const_mul _).continuousAt
  have hnear : ∀ᶠ d : ℝ in 𝓝 0, B * d ^ C.α₂ < 1 / 8 :=
    hcont.eventually_lt_const (by simp [Real.zero_rpow C.α₂_pos.ne'])
  obtain ⟨ε₁, hε₁, hεB⟩ := Metric.mem_nhds_iff.mp hnear
  let ε := min ε₀ (min ε₁ (τ ^ 2 / 8))
  have hεP : 0 < ε := lt_min hε₀ (lt_min hε₁ (div_pos (sq_pos_of_pos hτ.1) (by norm_num)))
  let K₁ := max K 0
  let K₂ := max 4 (20 * K₁ * (2 : ℝ) ^ α)
  let K₃ := max K₂ (2 * B)
  refine ⟨ε, K₃, hεP, ?_⟩
  intro x hx y hy hxy
  obtain ⟨A, b, hAb, hbb, hAf⟩ := hTrans x hx y hy (hxy.trans_le (min_le_left _ _))
  have hA : ‖(A : Coord du ds →L[ℝ] Coord du ds) -
      ContinuousLinearMap.id ℝ (Coord du ds)‖ ≤ 1 / 8 := by
    have hin : dist x y ∈ ball (0 : ℝ) ε₁ := by
      rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
      exact hxy.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    exact hAb.trans (hεB hin).le
  have hb : ‖b‖ ≤ τ / 8 := by
    refine hbb.trans ?_
    have h : dist x y ≤ τ ^ 2 / 8 :=
      hxy.le.trans ((min_le_right _ _).trans (min_le_right _ _))
    calc
      _ ≤ τ⁻¹ * (τ ^ 2 / 8) := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hτ.1.le)
      _ = _ := by field_simp
  obtain ⟨η, hG, hzero, hDzero, hLip, hHol, _⟩ := hGraphs y hy.1
  have hHol₁ : IsC1Hol α K₁ η :=
    ⟨hHol.1, fun u => (hHol.2.1 u).trans (le_max_left _ _),
      fun u v => (hHol.2.2 u v).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Real.rpow_nonneg (norm_nonneg _) _))⟩
  obtain ⟨e, g, hTransGraph, hReg, hSmoothI, hLipI, hSlope, hInner⟩ :=
    exists_affine_graph_transport (A : Coord du ds →L[ℝ] Coord du ds) hA b
      hα.le (le_max_right _ _) hHol₁ hLip hzero hτ.1 hb
  have hnorm (u : Eu du) : ‖((u, η u) : Coord du ds)‖ = ‖u‖ := by
    simp only [Prod.norm_def]
    apply max_eq_left
    simpa [hzero, dist_zero_right] using hLip.dist_le_mul u 0
  have hInnerR : (5 : ℝ) * τ / 7 ≤ Real.exp (-δ) * C.rad y := by
    have hExp : (5 : ℝ) / 7 ≤ Real.exp (-δ) := by
      have h := Real.add_one_le_exp (-δ)
      have hδ' := hδ.2.trans_le (min_le_right δ₀ _)
      linarith
    calc
      _ = 5 / 7 * τ := by ring
      _ ≤ _ := mul_le_mul hExp hy.2 hτ.1.le (Real.exp_pos _).le
  have hStrongReg : IsC1Hol α K₃ g :=
    ⟨hReg.1, fun a => (hReg.2.1 a).trans (le_max_left _ _),
      fun a a' => (hReg.2.2 a a').trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Real.rpow_nonneg (norm_nonneg _) _))⟩
  have hbEq : (C.chart x).symm y = b := by
    simpa only [C.chart_zero y hy.1, map_zero, zero_add] using (hAf 0
      (C.ball_subset_source y hy.1 (mem_ball_self (C.rad_pos y hy.1)))).2.2
  have hAtZero : b = (e 0, g (e 0)) := by
    simpa only [hzero, Prod.mk_zero_zero, map_zero, zero_add] using hTransGraph 0
  have hFirst : b.1 = e 0 := congrArg Prod.fst hAtZero
  have hDz (a : Eu du) : ‖fderiv ℝ g a‖ ≤ K₃ *
      (‖a - ((C.chart x).symm y).1‖ ^ α + dist x y ^ C.α₂) := by
    rw [hbEq]
    have hL : ‖e.symm a‖ ≤ (2 : ℝ) * ‖a - b.1‖ := by
      have h := hLipI.dist_le_mul a (e 0)
      rw [e.symm_apply_apply, dist_zero_right, dist_eq_norm, ← hFirst] at h
      exact h
    have hPow : ‖e.symm a‖ ^ α ≤ (2 : ℝ) ^ α * ‖a - b.1‖ ^ α := by
      rw [← Real.mul_rpow (by norm_num : 0 ≤ (2 : ℝ)) (norm_nonneg _)]
      exact Real.rpow_le_rpow (norm_nonneg _) hL hα.le
    have hDeriv : ‖fderiv ℝ η (e.symm a)‖ ≤ K₁ * ‖e.symm a‖ ^ α := by
      simpa only [hDzero, sub_zero] using hHol₁.2.2 (e.symm a) 0
    have hKsmall : 2 * K₁ * (2 : ℝ) ^ α ≤ K₃ := by
      have hK0 : (0 : ℝ) ≤ K₁ * (2 : ℝ) ^ α :=
        mul_nonneg (le_max_right _ _) (Real.rpow_nonneg (by norm_num) _)
      refine le_trans ?_ ((le_max_right (4 : ℝ) _).trans (le_max_left _ _))
      linarith only [hK0]
    calc
      _ ≤ 2 * (‖fderiv ℝ η (e.symm a)‖ + ‖(A : Coord du ds →L[ℝ] Coord du ds) -
            ContinuousLinearMap.id ℝ (Coord du ds)‖) := hSlope a
      _ ≤ 2 * (K₁ * ((2 : ℝ) ^ α * ‖a - b.1‖ ^ α) + B * dist x y ^ C.α₂) :=
        mul_le_mul_of_nonneg_left (add_le_add
          (hDeriv.trans (mul_le_mul_of_nonneg_left hPow (le_max_right _ _))) hAb) (by norm_num)
      _ = (2 * K₁ * (2 : ℝ) ^ α) * ‖a - b.1‖ ^ α + (2 * B) * dist x y ^ C.α₂ := by ring
      _ ≤ K₃ * ‖a - b.1‖ ^ α + K₃ * dist x y ^ C.α₂ :=
        add_le_add (mul_le_mul_of_nonneg_right hKsmall (Real.rpow_nonneg (norm_nonneg _) _))
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg dist_nonneg _))
      _ = _ := by ring
  refine ⟨g, hStrongReg, ?_, hDz, ?_, ?_, ?_⟩
  · rw [hbEq, hFirst]
    exact (congrArg Prod.snd hAtZero).symm
  · intro a ha
    obtain ⟨haOld, haNew⟩ := hInner a ha
    let u := e.symm a
    let p : Coord du ds := (u, η u)
    have hpU : p ∈ C.chartUnstable y := by rw [hG]; rfl
    have hpR : ‖p.1‖ < Real.exp (-δ) * C.rad y := haOld.trans_le hInnerR
    have hpB : p ∈ ball (0 : Coord du ds) (C.rad y) := by
      rw [mem_ball_zero_iff, hnorm]
      exact haOld.trans_le (by linarith [hy.2, hτ.1])
    have hEq := hTransGraph u
    rw [show e u = a from e.apply_symm_apply a] at hEq
    refine ⟨?_, p, ⟨hpU, hpR⟩, ?_⟩
    · rw [mem_ball_zero_iff, Prod.norm_def]
      exact max_lt (ha.trans (half_lt_self hτ.1)) haNew
    · rw [← hEq]
      exact (hAf _ (C.ball_subset_source y hy.1 hpB)).2.1.symm
  · intro q hq _ hmem
    obtain ⟨p, ⟨hpU, hpR⟩, hpEq⟩ := hmem
    have hpG : p.2 = η p.1 := by
      rw [hG] at hpU
      exact hpU
    have hpRep : p = (p.1, η p.1) := Prod.ext rfl hpG
    have hpB : p ∈ ball (0 : Coord du ds) (C.rad y) := by
      rw [hpRep, mem_ball_zero_iff, hnorm]
      exact hpR
    obtain ⟨hpS, hpMap, _⟩ := hAf p (C.ball_subset_source y hy.1 hpB)
    have hqEq : (A : Coord du ds →L[ℝ] Coord du ds) p + b = q :=
      (C.chart x).injOn hpS (C.ball_subset_source x hx.1 hq) (hpMap.trans hpEq)
    have hqG := hTransGraph p.1
    rw [← hpRep, hqEq] at hqG
    rw [hqG]
  · exact ⟨⟨η, e, A, b, hzero, hHol.1, hLip, hG, hSmoothI, hLipI,
      fun a ha => (hInner a ha).1, hA, fun q hq => ⟨(hAf q hq).1, (hAf q hq).2.1⟩, hTransGraph⟩⟩

include hRiem in
/-- The longitudinal plaque theorem with the exponent packaged together
with the constants for each Pesin block. -/
theorem unstable_plaque_graph_in_chart (hlam : 0 < lam) :
    ∃ δ₁ > 0, ∀ δ ∈ Ioo 0 δ₁, ∀ du ds : ℕ,
      ∀ (C : LyapunovCharts T'.toHomeomorph μ lam δ du ds),
      HasCoherentAffineCharts (I := I) C →
      ∃ τ₁ > 0, ∀ τ ∈ Ioo 0 τ₁, ∃ α ε K : ℝ, 0 < α ∧ 0 < ε ∧
        ∀ x ∈ C.pesinSet τ, ∀ y ∈ C.pesinSet τ, dist x y < ε →
          ∃ g : Eu du → Eu ds, IsC1Hol α K g ∧
            g ((C.chart x).symm y).1 = ((C.chart x).symm y).2 ∧
            (∀ a, ‖fderiv ℝ g a‖ ≤ K *
              (‖a - ((C.chart x).symm y).1‖ ^ α + dist x y ^ C.α₂)) ∧
            (∀ a : Eu du, ‖a‖ < τ / 2 →
              ((a, g a) : Coord du ds) ∈ ball 0 τ ∧
              C.chart x (a, g a) ∈ C.localUnstable y (Real.exp (-δ) * C.rad y)) ∧
            (∀ p ∈ ball (0 : Coord du ds) (C.rad x), ‖p.1‖ < τ / 2 →
              C.chart x p ∈ C.localUnstable y (C.rad y) → p.2 = g p.1) ∧
            Nonempty (UnstablePlaqueInChart C x y τ g) := by
  obtain ⟨δ₁, hδ₁, hCharts⟩ := unstable_plaque_graph_in_chart_uniform_exponent
    (I := I) (T' := T') (μ := μ) hlam
  refine ⟨δ₁, hδ₁, fun δ hδ du ds C hC => ?_⟩
  obtain ⟨α, hα, τ₁, hτ₁, hPlaques⟩ := hCharts δ hδ du ds C hC
  refine ⟨τ₁, hτ₁, fun τ hτ => ?_⟩
  obtain ⟨ε, K, hε, hGraphs⟩ := hPlaques τ hτ
  exact ⟨α, ε, K, hα, hε, hGraphs⟩

end RenormalisationCLT.Pesin.Maldonado
