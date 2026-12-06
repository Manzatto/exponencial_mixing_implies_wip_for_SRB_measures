import RenormalisationCLT.Pesin.Maldonado.FakeCSData
import RenormalisationCLT.Pesin.Maldonado.ChartIteration
import RenormalisationCLT.Pesin.Maldonado.Proofs.GoodBoxesPlaques

/-! Transport of finite chart estimates to the actual fake centre-stable leaves. -/

open Set Filter Topology MeasureTheory Metric

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado

variable {du ds : ℕ}

/-- A vertical graph crosses the whole box if its slope times the diameter of
the centre-stable base is smaller than its horizontal clearance at a reference point. -/
theorem isMostlyVertical_vGraph_of_clearance {γ A ξ r : ℝ} {c : Coord du ds}
    {φ : Eu ds → Eu du} {b : Eu ds} (hφ : IsC1Hol γ A φ) (hA : 0 ≤ A)
    (hr : 0 < r) (hb : b ∈ chartCube c.2 r)
    (hclear : ‖φ b - c.1‖ + 2 * A * r < ξ / Real.sqrt (du + 1)) :
    IsMostlyVertical γ A c ξ r (vGraph c r φ) := by
  have hLip : LipschitzWith A.toNNReal φ :=
    lipschitzWith_of_nnNorm_fderiv_le (hφ.1.differentiable one_ne_zero) (fun x =>
      NNReal.coe_le_coe.mp (by rw [Real.coe_toNNReal _ hA]; exact hφ.2.1 x))
  refine ⟨φ, hφ, fun p hp => ?_, rfl⟩
  have hsep : ‖p - b‖ ≤ 2 * r := by
    have hp' := mem_ball.mp (chartCube_subset_ball _ hr hp)
    have hb' := mem_ball.mp (chartCube_subset_ball _ hr hb)
    rw [dist_eq_norm] at hp' hb'
    have h := norm_sub_le_norm_sub_add_norm_sub p c.2 b
    linarith [norm_sub_rev c.2 b]
  have hΔ := hLip.dist_le_mul p b
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hA] at hΔ
  apply ball_subset_euclideanCube
  rw [mem_ball, dist_eq_norm, Fintype.card_fin]
  calc
    ‖φ p - c.1‖ ≤ ‖φ p - φ b‖ + ‖φ b - c.1‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ A * (2 * r) + ‖φ b - c.1‖ :=
      add_le_add_left (hΔ.trans (mul_le_mul_of_nonneg_left hsep hA)) _
    _ < ξ / Real.sqrt (du + 1) := by linarith

variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {T : M ≃ₜ M} {μ : Measure M}
  {lam δ : ℝ} (C : LyapunovCharts T μ lam δ du ds)

/-- Transfer the exponential centre-stable separation bound to the actual
dynamics once the two chart orbits stay in their domains. The two chart Lipschitz
constants account for `τ⁻²` and the variation of the radii for the extra `δ`. -/
theorem dist_iterate_le_of_fwd_chart_orbits {τ σ : ℝ} (hτ : 0 < τ)
    {w : M} (hw : w ∈ C.pesinSet τ) {p q : Coord du ds} {n : ℕ}
    (hp : ∀ j ≤ n, C.fwd w j p ∈ ball 0 (C.rad ((⇑T)^[j] w)))
    (hq : ∀ j ≤ n, C.fwd w j q ∈ ball 0 (C.rad ((⇑T)^[j] w)))
    (hsep : ∀ j ≤ n, ‖C.fwd w j p - C.fwd w j q‖ ≤ Real.exp (σ * j) * ‖p - q‖)
    (k : ℕ) (hk : k ≤ n) :
    dist ((⇑T)^[k] (C.chart w p)) ((⇑T)^[k] (C.chart w q)) ≤
      τ⁻¹ ^ 2 * Real.exp ((δ + σ) * k) * dist (C.chart w p) (C.chart w q) := by
  have hwreg : w ∈ C.reg := hw.1
  have h0p : p ∈ ball 0 (C.rad w) := hp 0 (Nat.zero_le _)
  have h0q : q ∈ ball 0 (C.rad w) := hq 0 (Nat.zero_le _)
  have hP := C.chart_fwd_eq_iterate_of_mem hwreg p k (fun i hi => hp i (hi.le.trans hk))
  have hQ := C.chart_fwd_eq_iterate_of_mem hwreg q k (fun i hi => hq i (hi.le.trans hk))
  have hinit : ‖p - q‖ ≤ τ⁻¹ * dist (C.chart w p) (C.chart w q) := by
    rw [← dist_eq_norm]
    exact (C.dist_le_chart w hwreg p h0p q h0q).trans
      (mul_le_mul_of_nonneg_right ((inv_le_inv₀ (C.rad_pos _ hwreg) hτ).2 hw.2)
        dist_nonneg)
  have hreg := C.iterate_mem_reg hwreg k
  have hr : (C.rad ((⇑T)^[k] w))⁻¹ ≤ τ⁻¹ * Real.exp (δ * k) := by
    rw [show δ * (k : ℝ) = -(-δ * k) by ring, Real.exp_neg, ← mul_inv]
    apply (inv_le_inv₀ (C.rad_pos _ hreg) (mul_pos hτ (Real.exp_pos _))).2
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left hw.2 (Real.exp_pos _).le).trans
      (C.rad_iterate_lower hwreg k)
  rw [← hP, ← hQ]
  calc
    _ ≤ (C.rad ((⇑T)^[k] w))⁻¹ * ‖C.fwd w k p - C.fwd w k q‖ := by
      rw [← dist_eq_norm]
      exact C.dist_chart_le _ hreg _ (hp k hk) _ (hq k hk)
    _ ≤ (τ⁻¹ * Real.exp (δ * k)) *
        (Real.exp (σ * k) * (τ⁻¹ * dist (C.chart w p) (C.chart w q))) := by
      exact mul_le_mul hr ((hsep k hk).trans
        (mul_le_mul_of_nonneg_left hinit (Real.exp_pos _).le))
        (norm_nonneg _) (by positivity)
    _ = _ := by rw [add_mul, Real.exp_add]; ring

/-- The geometric identification needed to apply a chart-level fake-leaf lemma.
The horizontal coordinate of a terminal chart must agree on the component with
the projected terminal map in the reference chart. -/
theorem fakeCSLeaf_image_subset_model {B Bb : BoxFamily M du ds} {ξ r ξb rb : ℝ}
    {n : ℕ} {j : Fin B.N} {Ij : Finset (Fin Bb.N)} {i : Fin Bb.N}
    {x w : M} (hxi : (⇑T)^[n] x ∈ Bb.box C ξb rb i)
    (hDisj : Pairwise (Function.onFun Disjoint (Bb.box C ξb rb)))
    (g : Coord du ds → Eu du) (F : CSGraphFoliation du ds)
    (hF : ∀ p, F.leaf p = {q | g q = g p})
    (hcoord : ∀ y ∈ connectedComponentIn (B.pullbackSet C Bb ξ r ξb rb n j Ij) x,
      g (C.fwd w n ((C.chart w).symm y)) = ((C.chart (Bb.z i)).symm ((⇑T)^[n] y)).1)
    (hx : x ∈ B.pullbackSet C Bb ξ r ξb rb n j Ij) :
    (C.chart w).symm '' B.fakeCSLeaf C Bb ξ r ξb rb n j Ij x ⊆
      C.fakeLeaf w n F ((C.chart w).symm x) := by
  rintro _ ⟨y, ⟨hy, hL⟩, rfl⟩
  obtain ⟨i', hi', hyL⟩ := mem_iUnion₂.mp hL
  have hiEq : i' = i := by
    by_contra hne
    exact Set.disjoint_left.mp (hDisj hne) hyL.1 hxi
  subst i'
  change C.fwd w n ((C.chart w).symm y) ∈ F.leaf (C.fwd w n ((C.chart w).symm x))
  rw [hF]
  exact (hcoord y hy).trans (hyL.2.2.trans (hcoord x (mem_connectedComponentIn hx)).symm)

/-- A whole vertical graph inside the initial box is the actual fake leaf
when it has the correct terminal label and stays in the terminal box. -/
theorem fakeCSLeaf_eq_vGraph_of_crossing {B Bb : BoxFamily M du ds}
    {τ e D γ l r ξ ξb rb : ℝ} (hB : IsGoodBoxFamily C τ e D γ l r ξ B)
    {n : ℕ} {j : Fin B.N} {Ij : Finset (Fin Bb.N)} {i : Fin Bb.N} (hi : i ∈ Ij)
    {x : M} (hx : x ∈ B.pullbackSet C Bb ξ r ξb rb n j Ij)
    {φ : Eu ds → Eu du} (hφ : Continuous φ)
    (hBox : vGraph (B.c j) r φ ⊆ B.hat ξ r j)
    (hSubset : (C.chart (B.z j)).symm '' B.fakeCSLeaf C Bb ξ r ξb rb n j Ij x ⊆
      vGraph (B.c j) r φ)
    (hCross : ∀ p ∈ vGraph (B.c j) r φ,
      (⇑T)^[n] (C.chart (B.z j) p) ∈ Bb.vertLeaf C ξb rb i ((⇑T)^[n] x))
    (hxi : (⇑T)^[n] x ∈ Bb.box C ξb rb i) :
    (C.chart (B.z j)).symm '' B.fakeCSLeaf C Bb ξ r ξb rb n j Ij x =
      vGraph (B.c j) r φ := by
  let V := vGraph (B.c j) r φ
  let c := C.chart (B.z j)
  let U := B.pullbackSet C Bb ξ r ξb rb n j Ij
  have hSrc : V ⊆ c.source :=
    hBox.trans ((hB.hat_subset j).trans (C.ball_subset_source _ (hB.center_mem j).1))
  have hxL : x ∈ B.fakeCSLeaf C Bb ξ r ξb rb n j Ij x :=
    ⟨mem_connectedComponentIn hx, mem_iUnion₂.mpr ⟨i, hi, hxi, hxi, rfl⟩⟩
  have hxTgt : x ∈ c.target := by
    obtain ⟨p, hp, rfl⟩ := hx.1
    exact c.map_source (C.ball_subset_source _ (hB.center_mem j).1 (hB.hat_subset j hp))
  have hxImage : x ∈ c '' V :=
    ⟨c.symm x, hSubset (mem_image_of_mem _ hxL), c.right_inv hxTgt⟩
  have hV : V = (fun b : Eu ds => (φ b, b) : Eu ds → Coord du ds) '' chartCube (B.c j).2 r := by
    ext p
    constructor
    · intro hp
      exact ⟨p.2, hp.1, Prod.ext hp.2.symm rfl⟩
    · rintro ⟨b, hb, rfl⟩
      exact ⟨hb, rfl⟩
  have hPre : IsPreconnected V := by
    rw [hV]
    exact (convex_euclideanCube _ _).isPreconnected.image _ (hφ.prodMk continuous_id).continuousOn
  have hInU : c '' V ⊆ U := by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨mem_image_of_mem _ (hBox hp), mem_iUnion₂.mpr ⟨i, hi, (hCross p hp).2.1⟩⟩
  have hComponent := (hPre.image _ (c.continuousOn.mono hSrc)).subset_connectedComponentIn hxImage hInU
  refine hSubset.antisymm fun p hp => ?_
  refine ⟨c p, ⟨hComponent (mem_image_of_mem _ hp), ?_⟩, c.left_inv (hSrc hp)⟩
  exact mem_iUnion₂.mpr ⟨i, hi, hCross p hp⟩

end RenormalisationCLT.Pesin.Maldonado
