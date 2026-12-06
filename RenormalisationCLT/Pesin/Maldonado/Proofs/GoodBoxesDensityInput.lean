import RenormalisationCLT.Pesin.Maldonado.Proofs.GoodBoxesDisintegration

/-! Applying a comparison of SRB conditionals to the Rokhlin kernel of a box family. -/

open Set Metric MeasureTheory Filter ProbabilityTheory
open scoped ENNReal

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado

universe u

variable {M : Type u} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
  {T : M ≃ₜ M} {μ : Measure M} {lam δ : ℝ} {du ds : ℕ}

/-- The indexed form of the SRB density comparison, for fixed Lyapunov charts. -/
def HasIndexedPlaqueDensity (C : LyapunovCharts T μ lam δ du ds) : Prop :=
  ∃ τ₀ > 0, ∀ τ ∈ Ioo 0 τ₀, ∀ η > 0, ∃ b > 0,
    ∀ (Ξ : Type u) [MeasurableSpace Ξ] [StandardBorelSpace Ξ]
      (plaque : Ξ → Set M) (center : Ξ → M) (X : Set M)
      (ν : Measure Ξ) (κ : Kernel Ξ M), IsMarkovKernel κ → MeasurableSet X →
      (∀ w, center w ∈ C.pesinSet τ) →
      (∀ w, plaque w ⊆ C.localUnstable (center w) (C.rad (center w))) →
      (∀ w, ∀ y ∈ plaque w, ∃ ρ > 0,
        C.localUnstable (center w) (C.rad (center w)) ∩ ball y ρ ⊆ plaque w) →
      (∀ w, diam (plaque w) < b) → Pairwise (Function.onFun Disjoint plaque) →
      (∀ w, ∀ᵐ y ∂(κ w), y ∈ plaque w) →
      (∀ S, MeasurableSet S → μ (S ∩ X) = ∫⁻ w, κ w S ∂ν) →
      ∀ (idx : M → Ξ), Measurable idx → (∀ w, ∀ y ∈ plaque w, idx y = w) →
      (∀ w, plaque w ⊆ X) →
      (∀ x ∈ X, x ∈ plaque (idx x)) →
      ∀ᵐ w ∂ν, ∀ A, MeasurableSet A →
        ApproxMul (1 + η) (κ w A) (μH[(du : ℝ)] (A ∩ plaque w) / μH[(du : ℝ)] (plaque w))

namespace BoxFamily

variable {C : LyapunovCharts T μ lam δ du ds} {B : BoxFamily M du ds} {ξ r l τ : ℝ}

private theorem plaqueOf_subset_localUnstable {i : Fin B.N} {z : M} (hz : z ∈ C.pesinSet τ) :
    B.plaqueOf C ξ r τ i z ⊆ C.localUnstable z (C.rad z) := by
  rintro _ ⟨⟨p, hp, rfl⟩, _⟩
  exact ⟨p, ⟨hp.1, hp.2.trans_le hz.2⟩, rfl⟩

private theorem plaqueOf_open_in_localUnstable {i : Fin B.N} {z : M} (hz : z ∈ C.pesinSet τ)
    (hCone : ∀ p ∈ C.chartUnstable z, ‖p‖ ≤ ‖p.1‖)
    (hOpen : IsOpen (B.box C ξ r i)) {y : M} (hy : y ∈ B.plaqueOf C ξ r τ i z) :
    ∃ ρ > 0, C.localUnstable z (C.rad z) ∩ ball y ρ ⊆ B.plaqueOf C ξ r τ i z := by
  let e := C.chart z
  let V := e.source ∩ {p : Coord du ds | ‖p.1‖ < τ}
  let U := (e '' V) ∩ B.box C ξ r i
  have hV : IsOpen V := e.open_source.inter (isOpen_lt continuous_fst.norm continuous_const)
  have hU : IsOpen U := (e.isOpen_image_of_subset_source hV inter_subset_left).inter hOpen
  have hyU : y ∈ U := by
    obtain ⟨⟨p, hp, rfl⟩, hyBox⟩ := hy
    exact ⟨⟨p, ⟨C.ball_subset_source _ hz.1 (mem_ball_zero_iff.mpr
      (((hCone p hp.1).trans_lt hp.2).trans_le hz.2)), hp.2⟩, rfl⟩, hyBox⟩
  obtain ⟨ρ, hρ, hBall⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hyU)
  refine ⟨ρ, hρ, ?_⟩
  rintro w ⟨⟨p, hp, rfl⟩, hw⟩
  obtain ⟨⟨q, hq, he⟩, hwBox⟩ := hBall hw
  have hpSrc := C.ball_subset_source _ hz.1 (mem_ball_zero_iff.mpr ((hCone p hp.1).trans_lt hp.2))
  have hpq : p = q := e.injOn hpSrc hq.1 he.symm
  refine ⟨⟨p, ⟨hp.1, ?_⟩, rfl⟩, hwBox⟩
  rw [hpq]
  exact hq.2

/-- The diameter of a plaque is bounded by the unstable width times the Lipschitz
constant of the box chart, once the stable width is no larger. -/
theorem diam_plaqueOf_le_of_good_box {ε D γ : ℝ} (hB : IsGoodBoxFamily C τ ε D γ l r ξ B)
    (hτ : 0 < τ) (hξ : 0 < ξ) (hr : 0 < r) (hrξ : r ≤ ξ)
    (i : Fin B.N) (y : M) : diam (B.plaqueOf C ξ r τ i y) ≤ τ⁻¹ * (2 * ξ) := by
  apply diam_le_of_forall_dist_le (by positivity)
  intro a ha b hb
  obtain ⟨p, hp, rfl⟩ := ha.2
  obtain ⟨q, hq, rfl⟩ := hb.2
  have hNorm (p : Coord du ds) (hp : p ∈ B.hat ξ r i) : dist p (B.c i) ≤ ξ := by
    rw [Prod.dist_eq]
    exact max_le ((mem_ball.mp (chartCube_subset_ball _ hξ hp.1)).le)
      ((mem_ball.mp (chartCube_subset_ball _ hr hp.2)).le.trans hrξ)
  have hPQ : dist p q ≤ 2 * ξ := by
    calc
      _ ≤ dist p (B.c i) + dist q (B.c i) := dist_triangle_right _ _ _
      _ ≤ ξ + ξ := add_le_add (hNorm p hp) (hNorm q hq)
      _ = _ := by ring
  calc
    _ ≤ (C.rad (B.z i))⁻¹ * dist p q := C.dist_chart_le _ (hB.center_mem i).1
      _ (hB.hat_subset i hp) _ (hB.hat_subset i hq)
    _ ≤ τ⁻¹ * (2 * ξ) := mul_le_mul (inv_anti₀ hτ (hB.center_mem i).2)
      hPQ dist_nonneg (inv_nonneg.mpr hτ.le)

/-- Uniform density comparison for the concrete disintegrations of open boxes. -/
theorem exists_plaqueDisintegration_conditionalApprox
    (hDensity : HasIndexedPlaqueDensity C)
    (hCone : ∀ z ∈ C.reg, ∀ p ∈ C.chartUnstable z, ‖p‖ ≤ ‖p.1‖) :
    ∃ τ₀ > 0, ∀ τ ∈ Ioo 0 τ₀, ∀ η > 0, ∃ b > 0,
      ∀ (B : BoxFamily M du ds) {ξ r l : ℝ} (P : PlaqueDisintegration C B ξ r l τ),
      (∀ i, IsOpen (B.box C ξ r i)) →
      (∀ w, diam (B.plaqueOf C ξ r τ (P.boxIndex w) (P.ctr w)) < b) →
      ∀ᵐ w ∂P.quotient, ∀ A, MeasurableSet A →
        ApproxMul (1 + η) (P.kernel w A)
          (μH[(du : ℝ)] (A ∩ B.plaqueOf C ξ r τ (P.boxIndex w) (P.ctr w)) /
            μH[(du : ℝ)] (B.plaqueOf C ξ r τ (P.boxIndex w) (P.ctr w))) := by
  classical
  obtain ⟨τ₀, hτ₀, hApprox⟩ := hDensity
  refine ⟨τ₀, hτ₀, fun τ hτ η hη => ?_⟩
  obtain ⟨b, hb, hBound⟩ := hApprox τ hτ η hη
  refine ⟨b, hb, fun B ξ r l P hOpen hDiam => ?_⟩
  by_cases hNE : Nonempty P.Ξ
  · let : MeasurableSpace P.Ξ := P.mΞ
    let : StandardBorelSpace P.Ξ := P.standardBorelSpace_Ξ
    let W (w : P.Ξ) := B.plaqueOf C ξ r τ (P.boxIndex w) (P.ctr w)
    have hCenter (w : P.Ξ) : P.ctr w ∈ C.pesinSet τ := (P.centers w).1.1.2
    obtain ⟨idx, hIdx, hIdxW⟩ := P.exists_ambientIndex hNE
    exact hBound P.Ξ W P.ctr P.carrier P.quotient P.kernel P.isMarkovKernel_kernel
      P.measurableSet_carrier hCenter (fun w => plaqueOf_subset_localUnstable (hCenter w))
      (fun w _ hy => plaqueOf_open_in_localUnstable (hCenter w) (hCone _ (hCenter w).1) (hOpen _) hy)
      hDiam P.disjoint P.support P.disintegration_carrier idx hIdx hIdxW
      (fun w => by rw [P.carrier_eq]; exact subset_iUnion W w)
      (fun x hx => by
        rw [P.carrier_eq] at hx
        obtain ⟨w, hw⟩ := mem_iUnion.mp hx
        simpa only [hIdxW w x hw] using hw)
  · exact Filter.Eventually.of_forall fun w => (hNE ⟨w⟩).elim

end BoxFamily

end RenormalisationCLT.Pesin.Maldonado
