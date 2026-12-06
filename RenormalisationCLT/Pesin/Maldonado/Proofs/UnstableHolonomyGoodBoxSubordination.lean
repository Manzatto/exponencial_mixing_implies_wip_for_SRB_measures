import RenormalisationCLT.Pesin.Maldonado.Proofs.FakeCSComponents
import RenormalisationCLT.Pesin.Maldonado.Proofs.Lemma52Plaques
import RenormalisationCLT.Pesin.Unstable.LeafAssembly

/-! Local subordination of whole good-box plaques. -/

open Bundle Filter Manifold MeasureTheory Metric Set
open scoped Topology

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado

variable {E H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [CompactSpace M] [ChartedSpace H M] [MeasurableSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]

/-- For small enough Lyapunov precision and box width, a good-box plaque is
subordinate at every point with an intrinsically contracting leaf ball. -/
theorem exists_goodBox_plaque_subordination (lam : ℝ) (hlam : 0 < lam) :
    ∃ δ₀ > 0, ∀ δ ∈ Ioo 0 δ₀, ∀ (T : M ≃ₜ M) (μ : Measure M) (du ds : ℕ)
      (C : LyapunovCharts T μ lam δ du ds), ∀ τ > 0, ∃ ξ₀ > 0,
      ∀ {ε D γ l r ξ : ℝ} {B : BoxFamily M du ds}, IsGoodBoxFamily C τ ε D γ l r ξ B →
      0 < r → r ≤ ξ → ξ < ξ₀ →
      ∀ i, ∀ w ∈ B.goodCenters C ξ r l τ i, ∀ x ∈ B.plaqueOf C ξ r τ i w,
      ∀ {β : ℝ} (L : ImmersedLeaf I M β), L.center = x → ∀ K R : ℝ, 0 < R →
      (∀ y ∈ L.ball R, ∀ n : ℕ,
        dist ((⇑T.symm)^[n] x) ((⇑T.symm)^[n] y) ≤ K * Real.exp (-(lam / 2 * n))) →
      B.plaqueOf C ξ r τ i w ⊆ globalUnstable T x ∧ L.IsIntrinsicNhd (B.plaqueOf C ξ r τ i w) := by
  obtain ⟨δ₁, hδ₁, hRec⟩ := exists_lemma52_recognition_precision hlam
  obtain ⟨δ₂, hδ₂, hBack⟩ := exists_lemma52_pulledBack_plaque_bound (M := M) lam hlam
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
  intro δ hδ T μ du ds C τ hτ
  obtain ⟨hκ, hcs, hu, hGap, hRate⟩ := hRec δ ⟨hδ.1, hδ.2.trans_le (min_le_left _ _)⟩
  obtain ⟨Λ, hΛ, hDecay⟩ :=
    hBack δ ⟨hδ.1, hδ.2.trans_le (min_le_right _ _)⟩ T μ du ds C τ hτ
  let A := 2 * τ⁻¹ ^ 3
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨min (Real.exp (-δ) * τ / Λ) (τ ^ 2 / 4 / A), by positivity, ?_⟩
  intro ε D γ l r ξ B hB hr hrξ hξ i w hw x hx β L hCenter K R hR hLeaf
  have hSize : Λ * ξ ≤ Real.exp (-δ) * τ := by
    rw [mul_comm]
    exact (lt_div_iff₀ hΛ |>.mp (hξ.trans_le (min_le_left _ _))).le
  have hBudget : A * ξ < τ ^ 2 / 4 := by
    rw [mul_comm]
    exact (lt_div_iff₀ hA).mp (hξ.trans_le (min_le_right _ _))
  have hDecay' (y : M) (hy : y ∈ B.plaqueOf C ξ r τ i w) (n : ℕ) :
      dist ((⇑T.symm)^[n] w) ((⇑T.symm)^[n] y) ≤ (A * ξ) * Real.exp (-(lam / 2 * n)) := by
    rw [dist_comm]
    convert hDecay hB hr hrξ hSize i w hw y hy n using 1
    dsimp [A]
    ring
  have hInLeaf (y : M) (hy : y ∈ B.plaqueOf C ξ r τ i w) : y ∈ globalUnstable T w := by
    refine ⟨lam / 2 / 2, by positivity, ?_⟩
    filter_upwards [PesinUnstable.eventually_mul_exp_le (C := A * ξ) (half_pos hlam)] with n hn
    simpa only [neg_mul] using (hDecay' y hy n).trans hn
  refine ⟨fun y hy => mem_globalUnstable_trans (mem_globalUnstable_symm (hInLeaf x hx)) (hInLeaf y hy), ?_⟩
  apply intrinsicNhd_of_localUnstable_inter_open C hτ hδ.1.le hκ
    (show lam / 4 < lam / 2 by linarith) (mul_nonneg hA.le (hr.le.trans hrξ)) hBudget
    hcs hu hGap hRate hw.2 (BoxFamily.isOpen_box_of_goodFamily hB i) hx.2 ?_ L hCenter hR hLeaf
  intro n
  apply (hDecay' x hx n).trans
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
    nlinarith [Nat.cast_nonneg (α := ℝ) n])) (mul_nonneg hA.le (hr.le.trans hrξ))

end RenormalisationCLT.Pesin.Maldonado
