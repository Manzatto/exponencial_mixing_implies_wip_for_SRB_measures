import RenormalisationCLT.Pesin.Maldonado.Proofs.FakeCSCoreGeometry

/-! The full crossings of the intermediate coarse boxes in Lemma 5.2. -/

open Set Metric MeasureTheory Manifold Bundle

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado

open BoxFamily

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [MeasurableSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 600000 in
include I in
/-- A terminal plaque through a regular endpoint pulls back inside the initial
plaque, if its pullback fits in the initial P4 margin. The recognition estimate
at the initial plaque centre rules out changing to another unstable plaque. -/
theorem exists_lemma52_pulledBack_full_plaque (lam : ℝ) (hlam : 0 < lam) :
    ∃ δ₀ > 0, ∀ δ ∈ Ioo 0 δ₀, ∀ (T : M ≃ₜ M) (μ : Measure M) (du ds : ℕ)
      (C : LyapunovCharts T μ lam δ du ds), ∀ τ > 0, ∃ Λ > 0,
      ∀ {B Bb : BoxFamily M du ds} {η D γ ξ r l ξb rb lb : ℝ},
        IsGoodBoxFamily C τ η D γ l r ξ B → IsGoodBoxFamily C τ η D γ lb rb ξb Bb →
        0 < r → r ≤ ξ → 0 < rb → rb ≤ ξb →
        Λ * ξ ≤ Real.exp (-δ) * τ → Λ * ξb ≤ Real.exp (-δ) * τ →
        0 < l → l ≤ τ / 4 → (2 * τ⁻¹ ^ 2 + 1) * ξ ≤ 3 / 4 * τ →
        ∀ n : ℕ, (2 * τ⁻¹ ^ 3) * (Real.exp (-(lam / 2 * n)) * ξb) < τ * l →
        (2 * τ⁻¹ ^ 3) * (ξ + Real.exp (-(lam / 2 * n)) * ξb) < τ ^ 2 / 4 →
        ∀ (j : Fin B.N) (i : Fin Bb.N) (z x : M),
          z ∈ B.goodCenters C ξ r l τ j → x ∈ B.plaqueOf C ξ r τ j z → x ∈ B.coreBox C ξ r l j →
          (⇑T)^[n] x ∈ Bb.goodCenters C ξb rb lb τ i →
          Bb.plaqueOf C ξb rb τ i ((⇑T)^[n] x) ⊆ (⇑T)^[n] '' B.plaqueOf C ξ r τ j z := by
  obtain ⟨δ₁, hδ₁, hCon⟩ := exists_lemma52_pulledBack_plaque_bound (M := M) lam hlam
  obtain ⟨δ₂, hδ₂, hRecognize⟩ := exists_lemma52_recognition_precision hlam
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
  intro δ hδ T μ du ds C τ hτ
  obtain ⟨Λ, hΛ, hBack⟩ := hCon δ ⟨hδ.1, hδ.2.trans_le (min_le_left _ _)⟩ T μ du ds C τ hτ
  obtain ⟨hκ, hcs, hu, hGap, hRate⟩ := hRecognize δ ⟨hδ.1, hδ.2.trans_le (min_le_right _ _)⟩
  refine ⟨Λ, hΛ, ?_⟩
  intro B Bb η D γ ξ r l ξb rb lb hB hBb hr hrξ hrb hrbξb hRad hRadb hl hl' hSize
    n hShift hBound j i z x hz hx hCore hxTerm y hy
  let u := (⇑T.symm)^[n] y
  let a := 2 * τ⁻¹ ^ 3
  let Q := a * (ξ + Real.exp (-(lam / 2 * n)) * ξb)
  have hξ : 0 < ξ := hr.trans_le hrξ
  have hξb : 0 < ξb := hrb.trans_le hrbξb
  have hQ : 0 ≤ Q := by dsimp [Q, a]; positivity
  have hInv := (show Function.LeftInverse (⇑T.symm) (⇑T) from T.symm_apply_apply).iterate n x
  have hX (k : ℕ) : dist ((⇑T.symm)^[k] z) ((⇑T.symm)^[k] x) ≤
      a * (Real.exp (-(lam / 2 * k)) * ξ) := by
    rw [dist_comm]
    exact hBack hB hr hrξ hRad j z hz x hx k
  have hY (k : ℕ) : dist ((⇑T.symm)^[k] x) ((⇑T.symm)^[k] u) ≤
      (a * (Real.exp (-(lam / 2 * n)) * ξb)) * Real.exp (-(lam / 2 * k)) := by
    have h := hBack hBb hrb hrbξb hRadb i _ hxTerm y hy (k + n)
    rw [Function.iterate_add_apply, Function.iterate_add_apply, hInv, dist_comm] at h
    refine h.trans_eq ?_
    rw [Nat.cast_add, show -(lam / 2 * ((k : ℝ) + n)) = -(lam / 2 * n) + -(lam / 2 * k) by ring,
      Real.exp_add]
    ring
  have hNear (k : ℕ) : dist ((⇑T.symm)^[k] z) ((⇑T.symm)^[k] u) ≤
      Q * Real.exp (-(lam / 4 * k)) := by
    calc
      _ ≤ dist ((⇑T.symm)^[k] z) ((⇑T.symm)^[k] x) +
          dist ((⇑T.symm)^[k] x) ((⇑T.symm)^[k] u) := dist_triangle _ _ _
      _ ≤ _ := add_le_add (hX k) (hY k)
      _ = Q * Real.exp (-(lam / 2 * k)) := by dsimp [Q]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right
        (by linarith only [hlam]) (Nat.cast_nonneg k)))) hQ
  have huUnstable := mem_localUnstable_of_admissible_backward_dist (I := I) C hτ hδ.1.le hκ hQ hBound
    hcs hu hGap hRate hz.2 hNear
  have huBox : u ∈ B.box C ξ r j := by
    have h := hBack hBb hrb hrbξb hRadb i _ hxTerm y hy n
    rw [hInv] at h
    exact ball_subset_box_of_mem_coreBox (I := I) hB hτ hξ hrξ hl hl' hSize hCore (mem_ball.mpr (h.trans_lt hShift))
  exact ⟨u, ⟨huUnstable, huBox⟩,
    (show Function.LeftInverse (⇑T) (⇑T.symm) from T.apply_symm_apply).iterate n y⟩

end RenormalisationCLT.Pesin.Maldonado
