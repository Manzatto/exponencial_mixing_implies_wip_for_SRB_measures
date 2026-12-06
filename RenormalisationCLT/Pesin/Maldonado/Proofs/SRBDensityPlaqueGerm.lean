import RenormalisationCLT.Pesin.Maldonado.Proofs.SRBDensityAreaReparametrization
import RenormalisationCLT.Pesin.Maldonado.Proofs.SRBDensityLocalLeafTopology
import RenormalisationCLT.Pesin.Maldonado.Proofs.ChartConstruction
import RenormalisationCLT.Pesin.Unstable.AffineChartSmooth

/-! Compare an unstable immersion with a transported Lyapunov chart plaque. -/

open Bundle Filter Function Manifold MeasureTheory Metric Set
open scoped ContDiff Manifold Topology

namespace RenormalisationCLT.Pesin.Maldonado.SRBDensityAux

open PesinUnstable.Charts

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [MeasurableSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [hRiem : IsRiemannianManifold I M]
  {T : M ≃ₘ^1⟮I, I⟯ M} {μ : Measure M} {du ds : ℕ} {lam δ γ : ℝ}

include hRiem in
/-- A locally uniformly contracting immersion has the same tangent
Jacobian as a transported chart graph through its point. The comparison
chart may be centered at a different point of the leaf. -/
theorem plaqueTransportJacobian_eq_of_locally_uniform_backward
    (C : LyapunovCharts T.toHomeomorph μ lam δ du ds) (hAffine : HasAffineCharts (I := I) C)
    (hδ : 0 ≤ δ) (hGap : 3 * δ ≤ γ) (hRate : lam / 2 ≤ γ - 2 * δ)
    (hBack : ∀ x ∈ C.reg, ∀ u ∈ C.chartUnstable x, ∀ v ∈ C.chartUnstable x, ∀ n : ℕ,
      ‖C.bwd x n u - C.bwd x n v‖ ≤ Real.exp (-γ * n) * ‖u - v‖)
    {F : Eu du → M} {u : Eu du} (hF : MDifferentiableAt 𝓘(ℝ, Eu du) I F u)
    (hImm : Injective (mfderiv 𝓘(ℝ, Eu du) I F u)) (S : M ≃ₘ^1⟮I, I⟯ M)
    {x : M} {τ : ℝ} (hτ : 0 < τ) (hx : x ∈ C.pesinSet τ)
    {η : Eu du → Eu ds} (hGraph : ∀ p, p ∈ C.chartUnstable x ↔ p.2 = η p.1)
    {a : Eu du} (hη : DifferentiableAt ℝ η a)
    (ha : ‖(a, η a)‖ ≤ 5 * τ / 7) (hAt : S.symm (F u) = C.chart x (a, η a))
    {U : Set (Eu du)} (hU : U ∈ 𝓝 u) {K q : ℝ} (hFast : γ - δ < q)
    (hNear : ∀ᶠ n : ℕ in atTop, ∀ v ∈ U,
      dist ((⇑T.toHomeomorph.symm)^[n] (S.symm (F v))) ((⇑T.toHomeomorph.symm)^[n] (S.symm (F u))) ≤
        K * Real.exp (-(q * n))) (g : M → M) :
    plaqueTransportJacobian I I F g u =
      plaqueTransportJacobian I I (fun t => S (C.chart x (t, η t))) g a := by
  let W := {t : Eu du | (t, η t) ∈ (C.chart x).source}
  let f : Eu du → M := ⇑S.symm ∘ F
  let G : Eu du → M := fun t => S (C.chart x (t, η t))
  let read (y : M) := ((C.chart x).symm (S.symm y)).1
  let p : Coord du ds := (a, η a)
  have hp : p ∈ C.chartUnstable x := (hGraph p).mpr rfl
  have hBall : p ∈ ball 0 (C.rad x) := mem_ball_zero_iff.mpr
    (ha.trans_lt ((show 5 * τ / 7 < τ by linarith).trans_le hx.2))
  have hSource : p ∈ (C.chart x).source := C.ball_subset_source x hx.1 hBall
  have hG : MDifferentiableAt 𝓘(ℝ, Eu du) I G a := by
    obtain ⟨c, L, hEq⟩ := hAffine x hx.1
    have hChart : MDifferentiableAt 𝓘(ℝ, Coord du ds) I (C.chart x) p := by
      rw [hEq] at hSource ⊢
      exact (contMDiffAt_affineChart hSource).mdifferentiableAt (by simp)
    exact (S.contMDiff.mdifferentiable one_ne_zero _).comp a
      (hChart.comp a (differentiableAt_id.prodMk hη).mdifferentiableAt)
  have hRead : MDifferentiableAt I 𝓘(ℝ, Eu du) read (F u) := by
    have hTarget : S.symm (F u) ∈ (C.chart x).target :=
      hAt.symm ▸ (C.chart x).map_source hSource
    obtain ⟨c, L, hEq⟩ := hAffine x hx.1
    have hChart : MDifferentiableAt I 𝓘(ℝ, Coord du ds) (C.chart x).symm (S.symm (F u)) := by
      rw [hEq] at hTarget ⊢
      exact (contMDiffAt_symm_affineChart hTarget).mdifferentiableAt (by simp)
    have hPr : DifferentiableAt ℝ (Prod.fst : Coord du ds → Eu du)
        ((C.chart x).symm (S.symm (F u))) := differentiableAt_fst
    exact hPr.mdifferentiableAt.comp (F u)
      (hChart.comp (F u) (S.symm.contMDiff.mdifferentiable one_ne_zero _))
  have hSub : ∀ᶠ t in 𝓝 u, F t ∈ G '' W := by
    have hN := preimage_chartUnstable_mem_nhds_of_locally_uniform_backward (I := I)
      C hδ hGap hRate hBack (S.symm.continuous.continuousAt.comp hF.continuousAt)
      hτ hx hp ha hAt hU hFast hNear (isOpen_ball.mem_nhds hBall)
    filter_upwards [hN] with t ht
    obtain ⟨z, ⟨hz, hzB⟩, hzEq⟩ := ht
    have hProd : (z.1, η z.1) = z := Prod.ext rfl ((hGraph z).mp hz).symm
    refine ⟨z.1, ?_, ?_⟩
    · change (z.1, η z.1) ∈ (C.chart x).source
      rw [hProd]
      exact C.ball_subset_source x hx.1 hzB
    · change S (C.chart x (z.1, η z.1)) = F t
      rw [hProd, hzEq]
      exact S.apply_symm_apply _
  apply plaqueTransportJacobian_eq_of_eventually_mem_plaque I I (read := read) (U := W)
    rfl (by rw [← S.apply_symm_apply (F u), hAt]) hSource hF hG hImm hRead ?_ hSub
  intro t ht
  change ((C.chart x).symm (S.symm (S (C.chart x (t, η t))))).1 = t
  rw [S.symm_apply_apply, (C.chart x).left_inv ht]

end RenormalisationCLT.Pesin.Maldonado.SRBDensityAux
