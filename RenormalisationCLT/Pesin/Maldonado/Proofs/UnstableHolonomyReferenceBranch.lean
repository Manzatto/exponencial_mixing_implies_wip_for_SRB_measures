import RenormalisationCLT.Pesin.Maldonado.Proofs.UnstableHolonomyBranch
import RenormalisationCLT.Pesin.Maldonado.Proofs.UnstableHolonomyOrbitTubes

/-! Passing from an anchored backward graph to the reference-box parameters. -/

open Set Metric MeasureTheory
open scoped ContDiff NNReal

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado

variable {M : Type*} [MetricSpace M] [MeasurableSpace M]
  {T : M ≃ₜ M} {μ : Measure M} {lam δ : ℝ} {du ds : ℕ}
  (C : LyapunovCharts T μ lam δ du ds)

/-- Express the complete backward graph of one affine section in the
reference-box parameter. The terminal centre agrees exactly with the
anchor's parameter in the box. -/
theorem exists_reference_branch_of_anchored_graph
    {w z : M} (hw : w ∈ C.reg) (hδ : 0 ≤ δ) (n : ℕ)
    (F : CSGraphFoliation du ds) (A : Coord du ds →L[ℝ] Coord du ds) (v : Coord du ds) {ε : ℝ≥0}
    (hA : ‖A - ContinuousLinearMap.id ℝ (Coord du ds)‖ ≤ (ε : ℝ)) (hε : (ε : ℝ) ≤ 1 / 2)
    (hTransition : ∀ p ∈ (C.chart w).source, C.chart z (A p + v) = C.chart w p)
    (hF : ∀ y, F.leaf y = {p | (A p + v).1 = (A y + v).1})
    (hFbound : ∀ y, LipschitzWith 1 (F.Φ y))
    (p : Coord du ds) {a : Eu du} {c : Eu ds} (hp : A p + v = (a, c))
    {g : Eu ds → Eu du} (hg : ContDiff ℝ 1 g) (hgLip : LipschitzWith 1 g)
    (hG : C.fakeLeaf ((⇑T.symm)^[n] w) n F (C.bwd w n p) = {q | q.1 = g q.2})
    (hGraph : ∀ x ∈ C.reg, ∀ k ≤ n, ∀ y, ∃ g₀ : Eu ds → Eu du,
      LipschitzWith 1 g₀ ∧ C.fakeLeaf x k F y = {u | u.1 = g₀ u.2})
    (hAnchor : ∀ i ≤ n, ‖C.bwd w i p‖ ≤ C.rad ((⇑T.symm)^[i] w) / 2)
    {t : ℝ} (hTube : (Real.exp δ + δ) ^ n * t ≤ Real.exp (-δ * n) * C.rad ((⇑T.symm)^[n] w) / 4) :
    let x := (⇑T.symm)^[n] w
    let b₀ := (C.bwd w n p).2
    ∃ e : Eu ds ≃ₜ Eu ds, e b₀ = c ∧ (g b₀, b₀) = C.bwd w n p ∧
      ContDiff ℝ 1 e ∧ ContDiff ℝ 1 e.symm ∧
      (∀ b, e b = (A (C.fwd x n (g b, b)) + v).2) ∧
      (∀ b, dist (e b) c ≤ 2 * (Real.exp δ + δ) ^ n * dist b b₀) ∧
      ∀ b ∈ ball b₀ t,
        (∀ j ≤ n, ‖C.fwd x j (g b, b)‖ ≤ 3 / 4 * C.rad ((⇑T)^[j] x) ∧
          C.chart ((⇑T)^[j] x) (C.fwd x j (g b, b)) = (⇑T)^[j] (C.chart x (g b, b))) ∧
        C.chart w (C.fwd x n (g b, b)) = C.chart z (a, e b) ∧
        ((⇑T.symm)^[n]) (C.chart z (a, e b)) = C.chart x (g b, b) := by
  intro x b₀
  have hw' : (⇑T)^[n] x = w :=
    (show Function.LeftInverse (⇑T) (⇑T.symm) from T.apply_symm_apply).iterate n _
  have hx := C.symm_iterate_mem_reg hw n
  let φ := F.Φ p
  have hRead (q : Coord du ds) : q.1 = g q.2 ↔ (C.fwd x n q).1 = φ (C.fwd x n q).2 := by
    have hEq : q ∈ C.fakeLeaf x n F (C.bwd w n p) ↔ C.fwd x n q ∈ F.leaf p := by
      change C.fwd x n q ∈ F.leaf (C.fwd x n (C.bwd w n p)) ↔ _
      rw [C.fwd_bwd w n p]
    rwa [hG] at hEq
  have hPhi (b : Eu ds) : (A (φ b, b) + v).1 = a := by
    have hb : (φ b, b) ∈ F.leaf p := rfl
    rw [hF] at hb
    exact hb.trans (congrArg Prod.fst hp)
  have hLeaf (q : Coord du ds) (hq : φ (C.fwd x n q).2 = (C.fwd x n q).1) :
      F.Φ (C.fwd x n q) = φ := by
    have h1 : C.fwd x n q ∈ F.leaf p := hq.symm
    have hEq : F.leaf (C.fwd x n q) = F.leaf p := by
      rw [hF, hF]
      rw [hF] at h1
      exact congrArg (fun v₀ : Eu du => {r | (A r + v).1 = v₀}) h1
    funext b
    have hb : (F.Φ (C.fwd x n q) b, b) ∈ F.leaf (C.fwd x n q) := rfl
    rwa [hEq] at hb
  have hPoint : (g b₀, b₀) = C.bwd w n p := by
    have hp' := (hRead (C.bwd w n p)).mpr (by rw [C.fwd_bwd]; exact F.mem_self p)
    exact Prod.ext hp'.symm rfl
  have hCentre (j : ℕ) (hj : j ≤ n) :
      ‖C.fwd x j (g b₀, b₀)‖ ≤ C.rad ((⇑T)^[j] x) / 2 := by
    have hI := Nat.sub_le n j
    have h := bwd_fwd_sub_of_le C x hI (C.bwd w n p)
    rw [hw', C.fwd_bwd w n p, Nat.sub_sub_self hj] at h
    have hW : (⇑T)^[j] x = (⇑T.symm)^[n - j] w := by
      change (⇑T)^[j] ((⇑T.symm)^[n] w) = _
      calc
        _ = (⇑T)^[j] ((⇑T.symm)^[j] ((⇑T.symm)^[n - j] w)) := by
          rw [← Function.iterate_add_apply, Nat.add_sub_of_le hj]
        _ = _ := (show Function.LeftInverse (⇑T) (⇑T.symm) from T.apply_symm_apply).iterate j _
    rw [hPoint, ← h, hW]
    exact hAnchor _ hI
  have hTransition' : ∀ p ∈ (C.chart ((⇑T)^[n] x)).source,
      C.chart z (A p + v) = C.chart ((⇑T)^[n] x) p := by
    rw [hw']
    exact hTransition
  obtain ⟨e, he, he', heb, heLip, heReal⟩ := exists_realized_transversal_branch C hx hδ n F A v
    hA hε hTransition' hg (F.contDiff p) hgLip (hFbound p) hRead hPhi hGraph hLeaf hCentre hTube
  have he0 : e b₀ = c := by
    rw [heb, hPoint, C.fwd_bwd, hp]
  refine ⟨e, he0, hPoint, he, he', heb, fun b => ?_, fun b hb => ?_⟩
  · rw [← he0]
    exact heLip b
  · obtain ⟨hAll, hEnd, hFinal⟩ := heReal b hb
    rw [hw'] at hEnd
    exact ⟨hAll, hEnd, hFinal⟩

end RenormalisationCLT.Pesin.Maldonado
