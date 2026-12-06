import RenormalisationCLT.Pesin.Maldonado.Proofs.FakeCSBoxCoordinates
import RenormalisationCLT.Pesin.Maldonado.Proofs.FakeCSJacobian
import RenormalisationCLT.Pesin.Maldonado.Proofs.FakeCSAffineGraphs
import RenormalisationCLT.Pesin.Maldonado.Proofs.FakeCSVertical

/-! The affine realization retained on a good pullback component. -/

open Set MeasureTheory Metric
open scoped NNReal

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado

variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {T : M ≃ₜ M}
  {μ : Measure M} {lam δ : ℝ} {du ds : ℕ}

/-- The reference charts give the actual terminal label in affine model
coordinates, with an orbit separation bound uniform over matching labels. -/
structure FakeCSComponentModel (C : LyapunovCharts T μ lam δ du ds)
    {B Bb : BoxFamily M du ds} (ξ r ξb rb eAffine : ℝ) (n : ℕ)
    (j : Fin B.N) (Ij : Finset (Fin Bb.N)) (i : Fin Bb.N) (x w : M) where
  sourceLinear : Coord du ds →L[ℝ] Coord du ds
  sourceOffset : Coord du ds
  terminalLinear : Coord du ds →L[ℝ] Coord du ds
  terminalOffset : Coord du ds
  source_near_id : ‖sourceLinear - ContinuousLinearMap.id ℝ (Coord du ds)‖ ≤ eAffine
  terminal_near_id : ‖terminalLinear - ContinuousLinearMap.id ℝ (Coord du ds)‖ ≤ eAffine
  source_eq : ∀ u ∈ connectedComponentIn (B.pullbackSet C Bb ξ r ξb rb n j Ij) x,
    (C.chart w).symm u = sourceLinear ((C.chart (B.z j)).symm u) + sourceOffset
  terminal_box : ∀ u ∈ connectedComponentIn (B.pullbackSet C Bb ξ r ξb rb n j Ij) x,
    (⇑T)^[n] u ∈ Bb.box C ξb rb i
  terminal_label : ∀ u ∈ connectedComponentIn (B.pullbackSet C Bb ξ r ξb rb n j Ij) x,
    (terminalLinear (C.fwd w n ((C.chart w).symm u)) + terminalOffset).1 =
      ((C.chart (Bb.z i)).symm ((⇑T)^[n] u)).1
  separation : ∀ u ∈ connectedComponentIn (B.pullbackSet C Bb ξ r ξb rb n j Ij) x,
    ∀ v ∈ connectedComponentIn (B.pullbackSet C Bb ξ r ξb rb n j Ij) x,
    ((C.chart (Bb.z i)).symm ((⇑T)^[n] u)).1 = ((C.chart (Bb.z i)).symm ((⇑T)^[n] v)).1 →
    ∀ k ≤ n, ‖C.fwd w k ((C.chart w).symm u) - C.fwd w k ((C.chart w).symm v)‖ ≤
      4 * r * Real.exp (Real.sqrt δ * k)

/-- When a difference in the reference chart is controlled by its stable
coordinate, a near-identity change of coordinates bounds its full norm by twice
the stable difference in the box chart. -/
theorem norm_le_twice_stable_of_affine_read {A : Coord du ds →L[ℝ] Coord du ds}
    (hA : ‖A - ContinuousLinearMap.id ℝ (Coord du ds)‖ ≤ 1 / 4)
    {p q : Coord du ds} (hEq : q = A p) (hVertical : ‖q‖ = ‖q.2‖) :
    ‖q‖ ≤ 2 * ‖p.2‖ := by
  have hMove : ‖q - p‖ ≤ (1 / 4) * ‖p‖ := by
    rw [hEq]
    exact ((A - ContinuousLinearMap.id ℝ (Coord du ds)).le_opNorm p).trans
      (mul_le_mul_of_nonneg_right hA (norm_nonneg _))
  have hp : ‖p‖ ≤ ‖q‖ + (1 / 4) * ‖p‖ := by
    calc
      ‖p‖ ≤ ‖p - q‖ + ‖q‖ := norm_le_norm_sub_add _ _
      _ ≤ _ := by rw [norm_sub_rev]; linarith only [hMove]
  have hStable : ‖q.2 - p.2‖ ≤ ‖q - p‖ := le_max_right _ _
  have hq : ‖q‖ ≤ ‖p.2‖ + (1 / 4) * ‖p‖ := by
    rw [hVertical]
    have h := norm_le_norm_sub_add q.2 p.2
    linarith only [h, hStable, hMove]
  linarith only [hp, hq, norm_nonneg p.2]

/-- Express the actual terminal label in the affine model and control
the model orbit of any two points with that label. -/
theorem fakeCSComponentModel_of_affine_coordinates [BorelSpace M]
    (C : LyapunovCharts T μ lam δ du ds) {B Bb : BoxFamily M du ds}
    {τ η D γ ξ r ξb rb l : ℝ} (hB : IsGoodBoxFamily C τ η D γ l r ξ B)
    (hr : 0 < r) (hδ : 0 ≤ δ) (hδhalf : δ ≤ 1 / 2)
    {n : ℕ} {j : Fin B.N} {Ij : Finset (Fin Bb.N)} {i : Fin Bb.N} {x w : M}
    (A B₁ : Coord du ds →L[ℝ] Coord du ds) (a b : Coord du ds) {eAffine : ℝ}
    (hA : ‖A - ContinuousLinearMap.id ℝ (Coord du ds)‖ ≤ eAffine)
    (hA₀ : ‖A - ContinuousLinearMap.id ℝ (Coord du ds)‖ ≤ 1 / 4)
    (hB₁ : ‖B₁ - ContinuousLinearMap.id ℝ (Coord du ds)‖ ≤ eAffine)
    (hB₀ : ‖B₁ - ContinuousLinearMap.id ℝ (Coord du ds)‖ ≤ δ / 2)
    (hAff : ∀ p ∈ (C.chart (B.z j)).source, (C.chart w).symm (C.chart (B.z j) p) = A p + a)
    (hAffb : ∀ p ∈ (C.chart ((⇑T)^[n] w)).source,
      (C.chart (Bb.z i)).symm (C.chart ((⇑T)^[n] w) p) = B₁ p + b)
    (hReal : ∀ u ∈ connectedComponentIn (B.pullbackSet C Bb ξ r ξb rb n j Ij) x,
      (⇑T)^[n] u ∈ Bb.box C ξb rb i ∧
      C.fwd w n ((C.chart w).symm u) ∈ (C.chart ((⇑T)^[n] w)).source ∧
      C.chart ((⇑T)^[n] w) (C.fwd w n ((C.chart w).symm u)) = (⇑T)^[n] u)
    {α κ : ℝ} (hκ : κ ≤ 1)
    (hGraph : ∀ F : CSGraphFoliation du ds,
      (∀ y t, ‖fderiv ℝ (F.Φ y) t‖ ≤ δ) →
      (∀ y t t', fderiv ℝ (F.Φ y) t = fderiv ℝ (F.Φ y) t') →
      ∀ p : Coord du ds, ∃ φ : Eu ds → Eu du, IsC1Hol α κ φ ∧
        C.fakeLeaf w n F p = {q | q.1 = φ q.2})
    (hSeparation : ∀ F : CSGraphFoliation du ds, (∀ y t, ‖fderiv ℝ (F.Φ y) t‖ ≤ δ) →
      ∀ p q : Coord du ds, q ∈ C.fakeLeaf w n F p → ∀ k ≤ n,
        ‖C.fwd w k p - C.fwd w k q‖ ≤ Real.exp (Real.sqrt δ * k) * ‖p - q‖) :
    Nonempty (FakeCSComponentModel C ξ r ξb rb eAffine n j Ij i x w) := by
  let U := B.pullbackSet C Bb ξ r ξb rb n j Ij
  let e := C.chart (B.z j)
  have hHat (u : M) (hu : u ∈ connectedComponentIn U x) : e.symm u ∈ B.hat ξ r j :=
    BoxFamily.symm_mem_hat_of_mem_box hB (connectedComponentIn_subset U x hu).1
  have hSrc (u : M) (hu : u ∈ connectedComponentIn U x) : (C.chart w).symm u = A (e.symm u) + a := by
    have huSrc := C.ball_subset_source _ (hB.center_mem j).1 (hB.hat_subset j (hHat u hu))
    have huTgt : u ∈ e.target := by
      obtain ⟨p, hp, rfl⟩ := (connectedComponentIn_subset U x hu).1
      exact e.map_source (C.ball_subset_source _ (hB.center_mem j).1 (hB.hat_subset j hp))
    have h := hAff _ huSrc
    rwa [e.right_inv huTgt] at h
  have hTerm (u : M) (hu : u ∈ connectedComponentIn U x) :
      (B₁ (C.fwd w n ((C.chart w).symm u)) + b).1 = ((C.chart (Bb.z i)).symm ((⇑T)^[n] u)).1 := by
    have h := hAffb _ (hReal u hu).2.1
    rw [(hReal u hu).2.2] at h
    exact (congrArg Prod.fst h).symm
  refine ⟨⟨A, a, B₁, b, hA, hB₁, hSrc, fun u hu => (hReal u hu).1, hTerm, ?_⟩⟩
  intro u hu v hv huv k hk
  have hd : (((δ / 2).toNNReal : ℝ≥0) : ℝ) = δ / 2 :=
    Real.coe_toNNReal _ (div_nonneg hδ (by norm_num))
  obtain ⟨F, hF, hD, hConst⟩ := exists_csGraphFoliation_of_affine_transition B₁ b
    (e := (δ / 2).toNNReal) (by rwa [hd]) (by rw [hd]; linarith only [hδhalf])
  have hD' : ∀ y t, ‖fderiv ℝ (F.Φ y) t‖ ≤ δ := fun y t => by
    have h := hD y t
    rw [hd] at h
    linarith only [h]
  let p := (C.chart w).symm u
  let q := (C.chart w).symm v
  have hSame : q ∈ C.fakeLeaf w n F p := by
    change C.fwd w n q ∈ F.leaf (C.fwd w n p)
    rw [hF]
    exact (hTerm v hv).trans (huv.symm.trans (hTerm u hu).symm)
  obtain ⟨φ, hφ, hEq⟩ := hGraph F hD' hConst p
  have hp : p.1 = φ p.2 := by
    have hMem : p ∈ C.fakeLeaf w n F p := F.mem_self _
    rw [hEq] at hMem
    exact hMem
  have hq : q.1 = φ q.2 := by rw [hEq] at hSame; exact hSame
  have hLip : LipschitzWith 1 φ :=
    lipschitzWith_of_nnNorm_fderiv_le (hφ.1.differentiable one_ne_zero)
      (fun s => NNReal.coe_le_coe.mp ((hφ.2.1 s).trans hκ))
  have hNorm : ‖p - q‖ = ‖(p - q).2‖ := by
    apply max_eq_right
    simpa only [Prod.fst_sub, Prod.snd_sub, ← dist_eq_norm, hp, hq, NNReal.coe_one, one_mul] using
      hLip.dist_le_mul p.2 q.2
  have hDiff : p - q = A (e.symm u - e.symm v) := by
    change (C.chart w).symm u - (C.chart w).symm v = _
    rw [hSrc u hu, hSrc v hv, map_sub, add_sub_add_right_eq_sub]
  have hStable : ‖(e.symm u - e.symm v).2‖ ≤ 2 * r := by
    have h₁ := mem_ball.mp (chartCube_subset_ball (B.c j).2 hr (hHat u hu).2)
    have h₂ := mem_ball.mp (chartCube_subset_ball (B.c j).2 hr (hHat v hv).2)
    rw [Prod.snd_sub, ← dist_eq_norm]
    exact (dist_triangle_right _ _ (B.c j).2).trans (by linarith only [h₁, h₂])
  have hInit : ‖p - q‖ ≤ 4 * r :=
    (norm_le_twice_stable_of_affine_read hA₀ hDiff hNorm).trans ((mul_le_mul_of_nonneg_left hStable
      (by norm_num)).trans_eq (by ring))
  exact (hSeparation F hD' p q hSame k hk).trans (((mul_le_mul_of_nonneg_left hInit
    (Real.exp_pos _).le)).trans_eq (by ring))

end RenormalisationCLT.Pesin.Maldonado
