import RenormalisationCLT.Pesin.Maldonado.Proofs.FakeCSGraphHolder
import RenormalisationCLT.Pesin.Maldonado.Proofs.FakeCSGraphInBox
import RenormalisationCLT.Pesin.Maldonado.Proofs.FakeCSBoxCoordinates
import RenormalisationCLT.Pesin.Maldonado.Proofs.FakeCSScales
import RenormalisationCLT.Pesin.Maldonado.Proofs.ChartBAffineTransitions

/-! The graph inclusion in (F1) on the good pullback components. -/

open Set Filter Topology Metric MeasureTheory Bundle
open scoped ENNReal Topology Manifold

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado

open BoxFamily

variable {M : Type*} [MetricSpace M] [MeasurableSpace M]

/-- On each Pesin set, the transitions between sufficiently close charts are
affine with arbitrarily small linear error. -/
def UniformAffineChartTransitions {T : M ≃ₜ M} {μ : Measure M} {lam δ : ℝ} {du ds : ℕ}
    (C : LyapunovCharts T μ lam δ du ds) : Prop :=
  ∀ τ > 0, ∀ e > 0, ∃ ρ > 0, ∀ x ∈ C.pesinSet τ, ∀ y ∈ C.pesinSet τ, dist x y < ρ →
    ∃ (A : Coord du ds →L[ℝ] Coord du ds) (b : Coord du ds),
      ‖A - ContinuousLinearMap.id ℝ (Coord du ds)‖ ≤ e ∧
      ∀ p ∈ (C.chart y).source, (C.chart x).symm (C.chart y p) = A p + b

section Riemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M' : Type*} [MetricSpace M'] [ChartedSpace H M'] [MeasurableSpace M']
  [RiemannianBundle (fun x : M' ↦ TangentSpace I x)] [IsRiemannianManifold I M']
  {T' : M' ≃ₘ^1⟮I, I⟯ M'} {μ : Measure M'} {lam δ : ℝ} {du ds : ℕ}

/-- Coherent affine Lyapunov charts supply the arbitrarily small transitions
used in the graph inclusion. -/
theorem uniformAffineChartTransitions_of_coherent {C : LyapunovCharts T'.toHomeomorph μ lam δ du ds}
    (hC : HasCoherentAffineCharts (I := I) C) : UniformAffineChartTransitions C := by
  obtain ⟨τ₀, hτ₀, hAff⟩ := exists_affine_transitions_of_coherent (I := I) hC
  intro τ hτ e he
  let t := min τ (τ₀ / 2)
  have ht : 0 < t := lt_min hτ (by positivity)
  have ht₀ : t < τ₀ := (min_le_right _ _).trans_lt (by linarith)
  obtain ⟨ε, hε, B, _, hAffine⟩ := hAff t ⟨ht, ht₀⟩
  let f (s : ℝ) := B * s ^ C.α₂
  have hCont : Continuous f := continuous_const.mul (Real.continuous_rpow_const C.α₂_pos.le)
  have hf₀ : f 0 < e := by simpa only [f, Real.zero_rpow C.α₂_pos.ne', mul_zero] using he
  obtain ⟨r, hr, hBall⟩ := Metric.mem_nhds_iff.mp (hCont.continuousAt.eventually_lt continuousAt_const hf₀)
  refine ⟨min ε r, lt_min hε hr, fun x hx y hy hxy => ?_⟩
  obtain ⟨A, b, hA, _, hEq⟩ :=
    hAffine x (C.pesinSet_antitone (min_le_left _ _) hx)
      y (C.pesinSet_antitone (min_le_left _ _) hy) (hxy.trans_le (min_le_left _ _))
  have hfxy : f (dist x y) < e := hBall (by
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
    exact hxy.trans_le (min_le_right _ _))
  exact ⟨A, b, hA.trans hfxy.le, fun p hp => (hEq p hp).2.2⟩

end Riemannian

/-- The good-component selection has the graph inclusion of (F1) whenever
the Lyapunov charts use coherent affine coordinates. -/
theorem exists_fakeCS_goodComponents_graph_subset [BorelSpace M]
    (lam : ℝ) (hlam : 0 < lam) (K₀ : ℝ) :
    ∃ δ₀ > 0, ∃ H > 0, ∀ δ ∈ Ioo 0 δ₀, ∀ (T : M ≃ₜ M) (μ : Measure M)
      [IsProbabilityMeasure μ] (du ds : ℕ) (C : LyapunovCharts T μ lam δ du ds), C.K ≤ K₀ →
      GoodBoxesMixing.ChartOpen C → UniformAffineChartTransitions C →
      ∃ α > 0, ∀ τ > 0, ∀ e ∈ Ioo 0 (1 / 8 : ℝ), ∀ (D β₀ γ : ℝ), 0 ≤ γ →
        ∀ l r ξ lb rb ξb : ℕ → ℝ, FakeCSScales β₀ γ δ (du + ds) l r ξ lb rb ξb →
        ∃ N, ∀ n > N, ∀ B Bb : BoxFamily M du ds,
          IsGoodBoxFamily C τ (e ^ 1000) D γ (l n) (r n) (ξ n) B →
          IsGoodBoxFamily C τ (e ^ 1000) D γ (lb n) (rb n) (ξb n) Bb →
          MeasurePreserving T μ μ →
          ∃ (J : Finset (Fin B.N)) (Good : Fin B.N → Set M),
            ENNReal.ofReal (1 - e ^ 80) < μ (⋃ j ∈ J, B.box C (ξ n) (r n) j) ∧
            ENNReal.ofReal (1 - e ^ 3) < μ (⋃ i, Bb.box C (ξb n) (rb n) i) ∧
            ∀ j ∈ J,
              let U := B.pullbackSet C Bb (ξ n) (r n) (ξb n) (rb n) n j Finset.univ
              Good j ⊆ U ∧
              (∀ x ∈ Good j, connectedComponentIn U x ⊆ Good j) ∧
              ENNReal.ofReal (1 - e ^ 2) * μ (B.box C (ξ n) (r n) j) ≤ μ (Good j) ∧
              ∀ x ∈ Good j, ∃ ψ : Eu ds → Eu du, IsC1Hol α (H * δ) ψ ∧
                (C.chart (B.z j)).symm '' B.fakeCSLeaf C Bb (ξ n) (r n) (ξb n) (rb n) n j
                  Finset.univ x ⊆ vGraph (B.c j) (r n) ψ := by
  obtain ⟨δ₁, hδ₁, hPoint⟩ := chart_fwd_eq_iterate_of_small_endpoints (M := M) lam hlam K₀
  obtain ⟨δ₂, hδ₂, H, hH, hGraph⟩ := fakeLeaf_graph_isC1Hol_of_const_deriv (M := M) lam hlam K₀
  refine ⟨min δ₁ (min δ₂ (1 / 2)), by positivity, 12 * (H + 1), by positivity, ?_⟩
  intro δ hδ T μ hμ du ds C hK hOpen hAffine
  have hδp := hδ.2.trans_le (min_le_left _ _)
  have hδg := hδ.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hδ' := hδ.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨hHδ, α, hα, hGraphs⟩ := hGraph δ ⟨hδ.1, hδg⟩ T μ du ds C hK
  refine ⟨α, hα.1, ?_⟩
  intro τ hτ e he D β₀ γ hγ l r ξ lb rb ξb hSc
  obtain ⟨ρ, hρ, hAT⟩ := hAffine τ hτ (δ / 2) (div_pos hδ.1 (by norm_num))
  let R (n : ℕ) := 2 * τ⁻¹ ^ 2 * ξ n
  let Rb (n : ℕ) := 2 * τ⁻¹ ^ 2 * ξb n
  let Λ := τ⁻¹ * (1 + 2 * τ⁻¹ ^ 2)
  have hR : SmallO R (fun n => Real.exp (-(n * (δ + Real.sqrt δ)))) :=
    (hSc.smallO_source_box_chart hγ).const_mul_real _
  have hRb : SmallO (fun n => (4 * τ⁻¹ ^ 2) * ξb n) (fun n => Real.exp (-(δ * n))) :=
    hSc.2.2.2.2.2.2.const_mul_real _
  obtain ⟨Np, hNp⟩ := hPoint δ ⟨hδ.1, hδp⟩ T μ du ds C hK τ hτ R _ hR hRb
  have hR₀ : Tendsto R atTop (𝓝 0) := by
    simpa only [R, mul_zero] using tendsto_const_nhds.mul hSc.1.2.1
  have hRb₀ : Tendsto Rb atTop (𝓝 0) := by
    simpa only [Rb, mul_zero] using tendsto_const_nhds.mul hSc.2.1.2.1
  have hΛ₀ : Tendsto (fun n => Λ * ξ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul hSc.1.2.1
  have hΛb₀ : Tendsto (fun n => Λ * ξb n) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul hSc.2.1.2.1
  have hEventually : ∀ᶠ n in atTop, r n ≤ ξ n ∧ rb n ≤ ξb n ∧
      R n < τ ∧ Rb n < τ ∧ Λ * ξ n < ρ ∧ Λ * ξb n < ρ := by
    filter_upwards [hSc.1.eventually_width_le_radius, hSc.2.1.eventually_width_le_radius,
      hR₀.eventually_lt_const hτ, hRb₀.eventually_lt_const hτ,
      hΛ₀.eventually_lt_const hρ, hΛb₀.eventually_lt_const hρ] with n hn hb hr hrb hc hcb
    exact ⟨hn, hb, hr, hrb, hc, hcb⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp hEventually
  refine ⟨max N Np, ?_⟩
  intro n hn B Bb hB hBb hPres
  obtain ⟨hr, hrb, hWidth, hWidthb, hCenter, hCenterb⟩ := hN n ((le_max_left _ _).trans hn.le)
  have hnp := (le_max_right N Np).trans_lt hn
  have hξ := (hSc.1.1 n).2.2
  have hξb := (hSc.2.1.1 n).2.2
  have hLarge : Rb n < (4 * τ⁻¹ ^ 2) * ξb n := by
    dsimp [Rb]
    nlinarith only [mul_pos (by positivity : 0 < τ⁻¹ ^ 2) hξb]
  obtain ⟨J, Good, hJ, hI, hGood⟩ := exists_fakeCS_goodComponents he.1 he.2 hB hBb hPres n
  refine ⟨J, Good, hJ, hI, fun j hj => ?_⟩
  obtain ⟨hSubset, hSat, hMass, hRef⟩ := hGood j hj
  refine ⟨hSubset, hSat, hMass, ?_⟩
  intro x hx
  let U := B.pullbackSet C Bb (ξ n) (r n) (ξb n) (rb n) n j Finset.univ
  obtain ⟨i, w, hw, hwτ, hwnτ, hwnCore⟩ := hRef x hx
  have hwj : w ∈ B.box C (ξ n) (r n) j := (connectedComponentIn_subset U x hw).1
  have hwni : (⇑T)^[n] w ∈ Bb.box C (ξb n) (rb n) i := coreBox_subset_box i hwnCore
  have hModel (p : Coord du ds) (hp : ‖p.2‖ < R n) (hp' : ‖C.fwd w n p‖ ≤ Rb n) :
      C.chart ((⇑T)^[n] w) (C.fwd w n p) = (⇑T)^[n] (C.chart w p) :=
    hNp n hnp w hwτ p hp (hp'.trans_lt hLarge) n le_rfl
  have hCoords := modelCoordinates_of_pullback_component C hOpen hB hBb hτ hξ hξb hr hrb
    hWidth.le hWidthb j i n Finset.univ hw hwτ hwnτ hwni hModel
  have hDist : dist (B.z j) w < ρ := by
    rw [dist_comm]
    exact (dist_reference_box_center_lt C hB hτ hr hwj).trans hCenter
  have hDistb : dist (Bb.z i) ((⇑T)^[n] w) < ρ := by
    rw [dist_comm]
    exact (dist_reference_box_center_lt C hBb hτ hrb hwni).trans hCenterb
  obtain ⟨A, b, hA, hAff⟩ := hAT _ (hB.center_mem j) _ hwτ hDist
  obtain ⟨Ab, bb, hAb, hAffb⟩ := hAT _ (hBb.center_mem i) _ hwnτ hDistb
  have hEnd (y : M) (hy : y ∈ connectedComponentIn U x) :
      C.fwd w n ((C.chart w).symm y) ∈ (C.chart ((⇑T)^[n] w)).source ∧
      C.chart ((⇑T)^[n] w) (C.fwd w n ((C.chart w).symm y)) = (⇑T)^[n] y := by
    have h := hCoords y hy
    rw [h.2.2.2.2.2]
    exact ⟨(C.chart ((⇑T)^[n] w)).map_target h.2.2.2.1,
      (C.chart ((⇑T)^[n] w)).right_inv h.2.2.2.1⟩
  exact fakeCSLeaf_image_subset_vGraph_of_affine_models C hB hBb (hSubset hx)
    (hCoords x (mem_connectedComponentIn (hSubset hx))).1
    (fun y hy => (hCoords y hy).2.1) hEnd A Ab b bb
    (hA.trans (by linarith [hδ.1])) hAb hAff hAffb hα.1.le
    (hα.2.trans C.α₂_le_one) hH.le hδ.1.le hδ'.le hHδ
    (fun F hF hConst => hGraphs F hF hConst w hwτ.1 n ((C.chart w).symm x))

end RenormalisationCLT.Pesin.Maldonado
