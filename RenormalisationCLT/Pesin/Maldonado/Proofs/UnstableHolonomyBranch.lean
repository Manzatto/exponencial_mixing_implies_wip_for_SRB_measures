import RenormalisationCLT.Pesin.Maldonado.Proofs.UnstableHolonomyLocal
import RenormalisationCLT.Pesin.Maldonado.Proofs.UnstableHolonomyAffineBases

/-! Realizing the local backward transversal maps inside the manifold. -/

open Set Metric MeasureTheory
open scoped ContDiff NNReal

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado

variable {M : Type*} [MetricSpace M] [MeasurableSpace M]
  {T : M ≃ₜ M} {μ : Measure M} {lam δ : ℝ} {du ds : ℕ}
  (C : LyapunovCharts T μ lam δ du ds)

/-- The local stable coordinate change for a backward graph can be used in
the manifold. Its parameter map is defined smoothly in both directions on
the whole Euclidean base. -/
theorem exists_realized_transversal_branch {x z : M} (hx : x ∈ C.reg) (hδ : 0 ≤ δ)
    (n : ℕ) (F : CSGraphFoliation du ds)
    (A : Coord du ds →L[ℝ] Coord du ds) (v : Coord du ds) {ε : ℝ≥0}
    (hA : ‖A - ContinuousLinearMap.id ℝ (Coord du ds)‖ ≤ (ε : ℝ)) (hε : (ε : ℝ) ≤ 1 / 2)
    (hTransition : ∀ p ∈ (C.chart ((⇑T)^[n] x)).source,
      C.chart z (A p + v) = C.chart ((⇑T)^[n] x) p)
    {g h : Eu ds → Eu du} (hg : ContDiff ℝ 1 g) (hh : ContDiff ℝ 1 h)
    (hgLip : LipschitzWith 1 g) (hhLip : LipschitzWith 1 h)
    (hG : ∀ p : Coord du ds, p.1 = g p.2 ↔ (C.fwd x n p).1 = h (C.fwd x n p).2)
    {a : Eu du} (hLabel : ∀ b, (A (h b, b) + v).1 = a)
    (hGraph : ∀ z ∈ C.reg, ∀ k ≤ n, ∀ w, ∃ k₀ : Eu ds → Eu du,
      LipschitzWith 1 k₀ ∧ C.fakeLeaf z k F w = {p | p.1 = k₀ p.2})
    (hLeaf : ∀ p, h ((C.fwd x n p).2) = (C.fwd x n p).1 →
      F.Φ (C.fwd x n p) = h)
    {b₀ : Eu ds}
    (hCenter : ∀ j ≤ n, ‖C.fwd x j (g b₀, b₀)‖ ≤ C.rad ((⇑T)^[j] x) / 2)
    {t : ℝ} (hTube : (Real.exp δ + δ) ^ n * t ≤ Real.exp (-δ * n) * C.rad x / 4) :
    ∃ e : Eu ds ≃ₜ Eu ds, ContDiff ℝ 1 e ∧ ContDiff ℝ 1 e.symm ∧
      (∀ b, e b = (A (C.fwd x n (g b, b)) + v).2) ∧
      (∀ b, dist (e b) (e b₀) ≤ 2 * (Real.exp δ + δ) ^ n * dist b b₀) ∧
      ∀ b ∈ ball b₀ t,
        (∀ j ≤ n, ‖C.fwd x j (g b, b)‖ ≤ 3 / 4 * C.rad ((⇑T)^[j] x) ∧
          C.chart ((⇑T)^[j] x) (C.fwd x j (g b, b)) = (⇑T)^[j] (C.chart x (g b, b))) ∧
        C.chart ((⇑T)^[n] x) (C.fwd x n (g b, b)) = C.chart z (a, e b) ∧
        ((⇑T.symm)^[n]) (C.chart z (a, e b)) = C.chart x (g b, b) := by
  let B := fwdTransversalBase C x n hg.continuous hh.continuous hG
  have hB (b : Eu ds) : B b = (C.fwd x n (g b, b)).2 := rfl
  have hFwd (b : Eu ds) : C.fwd x n (g b, b) = (h (B b), B b) :=
    Prod.ext ((hG (g b, b)).mp rfl) rfl
  have hB' (b : Eu ds) : B.symm b = (C.bwd ((⇑T)^[n] x) n (h b, b)).2 := rfl
  have hBD : ContDiff ℝ 1 B :=
    ((contDiff_fwd_of_charts C x n).comp (hg.prodMk contDiff_id)).snd
  have hBD' : ContDiff ℝ 1 B.symm :=
    ((contDiff_bwd C _ n).comp (hh.prodMk contDiff_id)).snd
  obtain ⟨S, hS, hSD, hSD', hSL⟩ := exists_smooth_stableBase_of_affine_transition A v hA hε hh hhLip
  let e := B.trans S
  have he (b : Eu ds) : e b = (A (C.fwd x n (g b, b)) + v).2 := by
    change S (B b) = _
    rw [hS, hFwd]
  have hMem (b : Eu ds) : (g b, b) ∈ C.fakeLeaf x n F (g b₀, b₀) := by
    have hb := (hG (g b, b)).mp rfl
    have hb₀ := (hG (g b₀, b₀)).mp rfl
    change (C.fwd x n (g b, b)).1 = F.Φ (C.fwd x n (g b₀, b₀)) (C.fwd x n (g b, b)).2
    rwa [hLeaf (g b₀, b₀) hb₀.symm]
  have hDiff (b : Eu ds) : ‖((g b, b) : Coord du ds) - (g b₀, b₀)‖ = dist b b₀ := by
    have hh := hgLip.dist_le_mul b b₀
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm] at hh
    rw [dist_eq_norm]
    exact max_eq_right hh
  refine ⟨e, hSD.comp hBD, hBD'.comp hSD', he, fun b => ?_, fun b hb => ?_⟩
  · have hMove := norm_fwd_sub_le_of_pullback_transversal C hx hδ F n (g b₀, b₀) (g b, b)
      (hMem b) hGraph n le_rfl
    rw [norm_sub_rev (C.fwd x n (g b₀, b₀)), norm_sub_rev ((g b₀, b₀) : Coord du ds), hDiff b] at hMove
    have hPart : dist (B b) (B b₀) ≤ (Real.exp δ + δ) ^ n * dist b b₀ := by
      rw [hB, hB, dist_eq_norm]
      exact (norm_snd_le (C.fwd x n (g b, b) - C.fwd x n (g b₀, b₀))).trans hMove
    exact (hSL.dist_le_mul _ _).trans (by norm_num; linarith only [hPart])
  · have hk : 0 ≤ (Real.exp δ + δ) ^ n := by positivity
    have hSmall : (Real.exp δ + δ) ^ n * ‖((g b₀, b₀) : Coord du ds) - (g b, b)‖ ≤
        Real.exp (-δ * n) * C.rad x / 4 := by
      rw [norm_sub_rev, hDiff]
      exact (mul_le_mul_of_nonneg_left (mem_ball.mp hb).le hk).trans hTube
    have hAll := chart_realization_of_transverse_tube C hx hδ F n (g b₀, b₀) (g b, b)
      (hMem b) hGraph hCenter hSmall
    obtain ⟨hBall, hReal⟩ := hAll n le_rfl
    have hR := C.rad_pos _ (C.iterate_mem_reg hx n)
    have hSrc := C.ball_subset_source _ (C.iterate_mem_reg hx n)
      (mem_ball_zero_iff.mpr (hBall.trans_lt (by linarith only [hR])))
    have hOut : (a, e b) = A (C.fwd x n (g b, b)) + v := Prod.ext
      (by rw [hFwd, hLabel]) (he b)
    have hEnd : C.chart z (a, e b) = C.chart ((⇑T)^[n] x) (C.fwd x n (g b, b)) := by
      rw [hOut]
      exact hTransition _ hSrc
    refine ⟨hAll, hEnd.symm, ?_⟩
    rw [hEnd, hReal]
    exact (show Function.LeftInverse (⇑T.symm) (⇑T) from T.symm_apply_apply).iterate n _

end RenormalisationCLT.Pesin.Maldonado
