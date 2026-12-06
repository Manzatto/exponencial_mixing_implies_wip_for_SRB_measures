import RenormalisationCLT.Pesin.Maldonado.Proofs.UnstableHolonomyReadPair
import RenormalisationCLT.Pesin.Maldonado.Proofs.UnstableHolonomyBranch

/-! An exact target stays on the opposite model graph when read in the backwards tube. -/

open Set Metric MeasureTheory Bundle
open scoped Manifold ContDiff

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [MeasurableSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [hRiem : IsRiemannianManifold I M]
  {T : M ≃ₜ M} {μ : Measure M} {lam δ : ℝ} {du ds : ℕ}
  (C : LyapunovCharts T μ lam δ du ds)

private theorem iterate_symm_iterate_apply {n j : ℕ} (hj : j ≤ n) (w : M) :
    (⇑T)^[j] ((⇑T.symm)^[n] w) = (⇑T.symm)^[n - j] w := by
  calc
    _ = (⇑T)^[j] ((⇑T.symm)^[j] ((⇑T.symm)^[n - j] w)) := by
      rw [← Function.iterate_add_apply, Nat.add_sub_of_le hj]
    _ = _ := (show Function.LeftInverse (⇑T) (⇑T.symm) from T.apply_symm_apply).iterate j _

include hRiem in
/-- If the source has been realized throughout its local return tube, its
exact holonomy partner reads on the other backward graph. The difference
in their stable readings is bounded by the backward approach. -/
theorem exists_exact_partner_stable_read
    {τ σ D : ℝ} (hτ : 0 < τ) (hD : 0 ≤ D) (hDτ : D < τ ^ 2 / 4) (hσ : 2 * δ ≤ σ)
    {w z y : M} (hw : w ∈ C.pesinSet τ) (n : ℕ) (p : Coord du ds)
    (hTube : let x := (⇑T.symm)^[n] w
      ∀ j ≤ n, ‖C.fwd x j p‖ ≤ 3 / 4 * C.rad ((⇑T)^[j] x) ∧
        C.chart ((⇑T)^[j] x) (C.fwd x j p) = (⇑T)^[j] (C.chart x p))
    (hNear : ∀ i ≤ n, dist ((⇑T.symm)^[i] y)
        ((⇑T.symm)^[i] (C.chart w (C.fwd ((⇑T.symm)^[n] w) n p))) ≤ D * Real.exp (-σ * i))
    (A : Coord du ds →L[ℝ] Coord du ds) (v : Coord du ds)
    (hTransition : ∀ q ∈ (C.chart w).source,
      A q + v ∈ (C.chart z).source ∧ C.chart z (A q + v) = C.chart w q)
    {a : Eu du} {c : Eu ds} (hSrc : (a, c) ∈ (C.chart z).source) (hy : C.chart z (a, c) = y)
    {g : Eu ds → Eu du}
    (hGraph : let x := (⇑T.symm)^[n] w
      ∀ q : Coord du ds, q.1 = g q.2 ↔ (A (C.fwd x n q) + v).1 = a)
    (e : Eu ds → Eu ds)
    (he : let x := (⇑T.symm)^[n] w
      ∀ b, e b = (A (C.fwd x n (g b, b)) + v).2) :
    ∃ b, e b = c ∧ ‖b - p.2‖ ≤ (τ⁻¹ * D) * Real.exp (-(σ - δ) * n) := by
  let x := (⇑T.symm)^[n] w
  let u := C.chart w (C.fwd x n p)
  let v₀ (i : ℕ) := C.fwd x (n - i) p
  have hReindex (i : ℕ) (hi : i ≤ n) : (⇑T)^[n - i] x = (⇑T.symm)^[i] w := by
    have h := iterate_symm_iterate_apply (T := T) (Nat.sub_le n i) w
    rwa [Nat.sub_sub_self hi] at h
  have hRead (i : ℕ) (hi : i ≤ n) :
      C.chart ((⇑T.symm)^[i] w) (v₀ i) = (⇑T.symm)^[i] u := by
    rw [← hReindex i hi]
    change C.chart ((⇑T)^[n - i] x) (C.fwd x (n - i) p) = _
    rw [(hTube (n - i) (Nat.sub_le _ _)).2]
    have ht := (hTube n le_rfl).2
    rw [iterate_symm_iterate_apply (T := T) (n := n) le_rfl, Nat.sub_self, Function.iterate_zero, id_eq] at ht
    rw [show u = (⇑T)^[n] (C.chart x p) from ht]
    exact (iterate_symm_iterate_apply (T := T.symm) hi _).symm
  have hInterior (i : ℕ) (hi : i ≤ n) :
      ‖v₀ i‖ ≤ 3 / 4 * C.rad ((⇑T.symm)^[i] w) := by
    rw [← hReindex i hi]
    exact (hTube _ (Nat.sub_le _ _)).1
  obtain ⟨q, hq⟩ := read_finite_backward_orbit_near_interior (I := I) C
    hτ hD hDτ hσ hw v₀ hInterior hRead hNear
  have hEq := bwd_eq_of_finite_read_in_ball C hw.1
    (fun i hi => (hq i hi).1) (fun i hi => (hq i hi).2.1) n le_rfl
  have hEnd : C.fwd x n (q n) = q 0 := by
    rw [← hEq]
    exact C.fwd_bwd w n _
  have hqSrc := C.ball_subset_source w hw.1 (by simpa only [Function.iterate_zero, id_eq] using (hq 0 (Nat.zero_le n)).1)
  obtain ⟨hOut, hOutEq⟩ := hTransition (q 0) hqSrc
  have hReadZero : C.chart w (q 0) = y := by
    simpa only [Function.iterate_zero, id_eq] using (hq 0 (Nat.zero_le n)).2.1
  have hCoord : A (q 0) + v = (a, c) :=
    (C.chart z).injOn hOut hSrc (hOutEq.trans (hReadZero.trans hy.symm))
  have hG : (q n).1 = g (q n).2 := (hGraph (q n)).mpr (by rw [hEnd, hCoord])
  refine ⟨(q n).2, ?_, ?_⟩
  · rw [he, show (g (q n).2, (q n).2) = q n from Prod.ext hG.symm rfl, hEnd, hCoord]
  · have hNorm := (hq n le_rfl).2.2
    rw [show v₀ n = p from by simp [v₀, LyapunovCharts.fwd]] at hNorm
    exact (norm_snd_le (q n - p)).trans hNorm

end RenormalisationCLT.Pesin.Maldonado
