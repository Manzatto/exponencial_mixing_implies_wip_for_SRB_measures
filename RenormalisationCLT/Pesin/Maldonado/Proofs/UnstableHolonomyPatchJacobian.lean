import RenormalisationCLT.Pesin.Maldonado.Proofs.UnstableHolonomyJacobianBound
import RenormalisationCLT.Pesin.Maldonado.Proofs.UnstableHolonomyOrbitTubes

/-! The uniform determinant bound on every shrinking model patch. -/

open Set MeasureTheory
open scoped ContDiff

noncomputable section

set_option maxHeartbeats 3500000

namespace RenormalisationCLT.Pesin.Maldonado

open ChartBA10

variable {M : Type*} [MetricSpace M] [MeasurableSpace M]
  {T : M ≃ₜ M} {μ : Measure M} {lam : ℝ} {du ds : ℕ}

/-- After expressing both model branches in the same reference chart, the
determinant of their holonomy is bounded uniformly over the length of the
finite backward segment and the position of its anchor. -/
theorem exists_cdet_model_holonomy_bound_of_shrinking_patch (hlam : 0 < lam) :
    ∃ δ₀ > 0, ∀ δ ∈ Ioo 0 δ₀, ∀ (C : LyapunovCharts T μ lam δ du ds),
      0 < C.K⁻¹ - δ → ∀ a > (0 : ℝ), 2 * δ ≤ a →
        ∀ σ : ℝ, a ≤ σ → ∀ R ≥ (0 : ℝ), ∀ D ≥ (0 : ℝ), ∃ J > (0 : ℝ),
          ∀ w ∈ C.reg, ∀ n : ℕ, ∀ (A : Coord du ds →L[ℝ] Coord du ds) (v : Coord du ds),
          ∀ {ε : ℝ}, ‖A - ContinuousLinearMap.id ℝ (Coord du ds)‖ ≤ ε → ε < 1 →
          ∀ (F : CSGraphFoliation du ds),
            (∀ y, F.leaf y = {p | (A p + v).1 = (A y + v).1}) →
            (∀ y b c, fderiv ℝ (F.Φ y) b = fderiv ℝ (F.Φ y) c) →
            (∀ x ∈ C.reg, ∀ k ≤ n, ∀ y, ∃ g : Eu ds → Eu du,
              LipschitzWith 1 g ∧ C.fakeLeaf x k F y = {p | p.1 = g p.2}) →
            ∀ y₁ y₂ : Coord du ds, (∀ i ≤ n, ‖C.bwd w i y₁ - C.bwd w i y₂‖ ≤ D * Real.exp (-σ * i)) →
            ∀ {g₁ g₂ : ℕ → Eu ds → Eu du},
              (∀ i, ContDiff ℝ 1 (g₁ i)) → (∀ i b, ‖fderiv ℝ (g₁ i) b‖ ≤ 1) →
              (∀ i (p : Coord du ds), p.1 = g₁ i p.2 ↔ C.fwd ((⇑T.symm)^[i] w) i p ∈ F.leaf y₁) →
              (∀ i, ContDiff ℝ 1 (g₂ i)) → (∀ i b, ‖fderiv ℝ (g₂ i) b‖ ≤ 1) →
              (∀ i (p : Coord du ds), p.1 = g₂ i p.2 ↔ C.fwd ((⇑T.symm)^[i] w) i p ∈ F.leaf y₂) →
              ∀ (e₁ e₂ : Eu ds ≃ₜ Eu ds), ContDiff ℝ 1 e₁ → ContDiff ℝ 1 e₁.symm → ContDiff ℝ 1 e₂ →
              (∀ b, e₁ b = (A (C.fwd ((⇑T.symm)^[n] w) n (g₁ n b, b)) + v).2) →
              (∀ b, e₂ b = (A (C.fwd ((⇑T.symm)^[n] w) n (g₂ n b, b)) + v).2) →
              ∀ b, ‖((g₁ n b, b) : Coord du ds) - C.bwd w n y₁‖ ≤ R * Real.exp (-a * n) →
                ‖((g₂ n b, b) : Coord du ds) - C.bwd w n y₂‖ ≤ R * Real.exp (-a * n) →
                |cdet (fderiv ℝ (e₁.symm.trans e₂) (e₁ b))| ≤ J := by
  obtain ⟨δ₀, hδ₀, hBound⟩ := exists_cdet_backwardGraphProjection_ratio_bound (T := T) (μ := μ)
    (du := du) (ds := ds) hlam
  refine ⟨δ₀, hδ₀, fun δ hδ C hm a ha hδa σ hσ R hR D hD => ?_⟩
  obtain ⟨J, hJ, hEst⟩ := hBound δ hδ C hm a ha (R + R + D) (by positivity)
  refine ⟨J, hJ, fun w hw n A v ε hA hε F hF hAff hGraphs y₁ y₂ hAnchor g₁ g₂ hg₁ hD₁ hG₁
    hg₂ hD₂ hG₂ e₁ e₂ he₁ he₁' he₂ he₁Eq he₂Eq b hb₁ hb₂ => ?_⟩
  let x := (⇑T.symm)^[n] w
  let p₁ := C.fwd x n (g₁ n b, b)
  let p₂ := C.fwd x n (g₂ n b, b)
  have hx : x ∈ C.reg := C.symm_iterate_mem_reg hw n
  have hW : (⇑T)^[n] x = w :=
    (show Function.LeftInverse (⇑T) (⇑T.symm) from T.apply_symm_apply).iterate n _
  have hp₁ : p₁ ∈ F.leaf y₁ := (hG₁ n (g₁ n b, b)).mp rfl
  have hp₂ : p₂ ∈ F.leaf y₂ := (hG₂ n (g₂ n b, b)).mp rfl
  have hRead₁ (acc : Eu ds) : (A (g₁ 0 acc, acc) + v).1 = (A y₁ + v).1 := by
    have h := (hG₁ 0 (g₁ 0 acc, acc)).mp rfl
    rwa [hF] at h
  have hRead₂ (acc : Eu ds) : (A (g₂ 0 acc, acc) + v).1 = (A y₂ + v).1 := by
    have h := (hG₂ 0 (g₂ 0 acc, acc)).mp rfl
    rwa [hF] at h
  have hφ₁ : g₁ 0 = F.Φ y₁ := funext fun b₀ => (hG₁ 0 (g₁ 0 b₀, b₀)).mp rfl
  have hφ₂ : g₂ 0 = F.Φ y₂ := funext fun b₀ => (hG₂ 0 (g₂ 0 b₀, b₀)).mp rfl
  have hSlope : fderiv ℝ (g₁ 0) p₁.2 = fderiv ℝ (g₂ 0) p₂.2 :=
    (fderiv_eq_of_parallel_affine_sections A v hA hε (hg₁ 0) (hg₂ 0) hRead₁ hRead₂ p₁.2).trans
      (by rw [hφ₂]; exact hAff y₂ _ _)
  have hTube {y : Coord du ds} {g : ℕ → Eu ds → Eu du}
      (hG : ∀ i (p : Coord du ds), p.1 = g i p.2 ↔ C.fwd ((⇑T.symm)^[i] w) i p ∈ F.leaf y)
      (h : ‖((g n b, b) : Coord du ds) - C.bwd w n y‖ ≤ R * Real.exp (-a * n)) :
      ∀ i ≤ n, ‖C.bwd w i (C.fwd x n (g n b, b)) - C.bwd w i y‖ ≤ R * Real.exp (-a * i) := by
    have hMem : (g n b, b) ∈ C.fakeLeaf x n F (C.bwd w n y) := by
      change C.fwd x n (g n b, b) ∈ F.leaf (C.fwd x n (C.bwd w n y))
      rw [C.fwd_bwd w n y]
      exact (hG n _).mp rfl
    intro i hi
    have hEst' := norm_bwd_sub_le_of_transverse_patch C hx hδ.1.le F n
      (g n b, b) (C.bwd w n y) hMem hGraphs (a := a) (L := R) hδa hR h i hi
    rwa [hW, C.fwd_bwd w n y] at hEst'
  have hSum (i : ℕ) (hi : i ≤ n) :
      ‖C.bwd w i p₁ - C.bwd w i p₂‖ ≤ (R + R + D) * Real.exp (-a * i) := by
    apply norm_sub_of_transverse_tubes (P := fun k => C.bwd w k p₁)
      (Q := fun k => C.bwd w k p₂) (P₀ := fun k => C.bwd w k y₁) (Q₀ := fun k => C.bwd w k y₂)
      hσ hD _ _ (hAnchor i hi)
    · exact hTube hG₁ hb₁ i hi
    · exact hTube hG₂ hb₂ i hi
  have hN₁ (q : Coord du ds) : q.1 = g₁ n q.2 ↔ (C.fwd x n q).1 = g₁ 0 (C.fwd x n q).2 := by
    rw [hφ₁]
    exact hG₁ n q
  have hN₂ (q : Coord du ds) : q.1 = g₂ n q.2 ↔ (C.fwd x n q).1 = g₂ 0 (C.fwd x n q).2 := by
    rw [hφ₂]
    exact hG₂ n q
  let Q₁ := fwdTransversalBase C x n (hg₁ n).continuous (hg₁ 0).continuous hN₁
  let Q₂ := fwdTransversalBase C x n (hg₂ n).continuous (hg₂ 0).continuous hN₂
  have hQ₁ : ContDiff ℝ 1 Q₁ := ((contDiff_fwd_of_charts C x n).comp ((hg₁ n).prodMk contDiff_id)).snd
  have hQ₂ : ContDiff ℝ 1 Q₂ := ((contDiff_fwd_of_charts C x n).comp ((hg₂ n).prodMk contDiff_id)).snd
  have hGQ₁ (b' : Eu ds) : C.fwd x n (g₁ n b', b') = (g₁ 0 (Q₁ b'), Q₁ b') :=
    Prod.ext ((hN₁ _).mp rfl) rfl
  have hGQ₂ (b' : Eu ds) : C.fwd x n (g₂ n b', b') = (g₂ 0 (Q₂ b'), Q₂ b') :=
    Prod.ext ((hN₂ _).mp rfl) rfl
  have hE₁ (b' : Eu ds) : e₁ b' = (A (g₁ 0 (Q₁ b'), Q₁ b') + v).2 := by rw [he₁Eq, hGQ₁]
  have hE₂ (b' : Eu ds) : e₂ b' = (A (g₂ 0 (Q₂ b'), Q₂ b') + v).2 := by rw [he₂Eq, hGQ₂]
  rw [abs_cdet_modelHolonomy_eq_of_parallel_sections A v hA hε (hg₁ 0) (hg₂ 0) hRead₁ hRead₂
    (by rw [hφ₂]; exact hAff y₂) Q₁ Q₂ e₁ e₂ hQ₁ hQ₂ he₁ he₁' he₂ hE₁ hE₂ b]
  have hP₁ : C.bwd w n p₁ = (g₁ n b, b) := by
    rw [← hW]
    exact C.bwd_fwd x n _
  have hP₂ : C.bwd w n p₂ = (g₂ n b, b) := by
    rw [← hW]
    exact C.bwd_fwd x n _
  have h := hEst w hw hg₁ hD₁ hG₁ hg₂ hD₂ hG₂ p₁ hp₁ p₂ hp₂ n hSlope hSum
  rwa [hP₁, hP₂] at h

end RenormalisationCLT.Pesin.Maldonado
