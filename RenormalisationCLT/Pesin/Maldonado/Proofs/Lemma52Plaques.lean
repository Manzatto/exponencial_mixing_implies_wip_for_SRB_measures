import RenormalisationCLT.Pesin.Maldonado.GoodBoxesData
import RenormalisationCLT.Pesin.Maldonado.Proofs.ChartA2
import RenormalisationCLT.Pesin.Maldonado.Proofs.GoodBoxesPlaqueUniqueness
import RenormalisationCLT.Pesin.Maldonado.Proofs.GoodBoxesPlaques
import RenormalisationCLT.Pesin.Maldonado.Proofs.UnstableOrbits
import RenormalisationCLT.Pesin.Unstable.LeafMetric

/-! Connectedness and measurability for the whole plaques in (U2). -/

open Set Filter Topology MeasureTheory Metric Manifold Bundle
open scoped ENNReal Topology

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado

variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {du ds : ℕ}
  {T : M ≃ₜ M} {μ : Measure M} {lam δ : ℝ}
  {C : LyapunovCharts T μ lam δ du ds} {τ ε D γ l r ξ : ℝ} {B : BoxFamily M du ds}

/-- The P6 graph parametrizes the ambient plaque on the entire unstable
coordinate cube. In particular each such plaque is path-connected and Borel. -/
theorem IsGoodBoxFamily.isPathConnected_measurableSet_plaqueOf [BorelSpace M]
    (hB : IsGoodBoxFamily C τ ε D γ l r ξ B) (hξ : 0 < ξ) {i : Fin B.N} {z : M}
    (hz : z ∈ B.goodCenters C ξ r l τ i) :
    IsPathConnected (B.plaqueOf C ξ r τ i z) ∧ MeasurableSet (B.plaqueOf C ξ r τ i z) := by
  obtain ⟨A, η, hη, _, hGraphEq⟩ := hB.plaque_graph i z hz
  let e := C.chart (B.z i)
  let W := B.plaqueOf C ξ r τ i z
  let F (a : Eu du) : Coord du ds := (a, η a)
  let U := chartCube (B.c i).1 ξ
  have hWTarget : W ⊆ e.target := by
    rintro w ⟨_, p, hp, rfl⟩
    exact e.map_source (C.ball_subset_source (B.z i) (hB.center_mem i).1 (hB.hat_subset i hp))
  have hEq : hGraph (B.c i) ξ η = F '' U := by
    ext p
    constructor
    · rintro ⟨hp, hp'⟩
      exact ⟨p.1, hp, Prod.ext rfl hp'.symm⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨ha, rfl⟩
  have hGraphSource : hGraph (B.c i) ξ η ⊆ e.source := by
    rw [← hGraphEq]
    exact image_subset_iff.mpr (fun w hw => e.map_target (hWTarget hw))
  have hW : W = e '' hGraph (B.c i) ξ η := by
    rw [← hGraphEq]
    ext w
    constructor
    · intro hw
      exact ⟨e.symm w, mem_image_of_mem e.symm hw, e.right_inv (hWTarget hw)⟩
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      rwa [e.right_inv (hWTarget hy)]
  have hGraphConn : IsPathConnected (hGraph (B.c i) ξ η) := by
    rw [hEq]
    have hU : IsPathConnected U := (convex_euclideanCube _ _).isPathConnected
      ⟨(B.c i).1, mem_chartCube_self _ hξ⟩
    exact hU.image (continuous_id.prodMk hη.1.continuous)
  have hGraphMeas : MeasurableSet (hGraph (B.c i) ξ η) := by
    rw [hEq]
    have hU : IsOpen U := isOpen_euclideanCube _ _
    exact hU.measurableSet.image_of_continuousOn_injOn
      (continuous_id.prodMk hη.1.continuous).continuousOn (fun _ _ _ _ h => congrArg Prod.fst h)
  change IsPathConnected W ∧ MeasurableSet W
  rw [hW]
  exact ⟨hGraphConn.image' (e.continuousOn.mono hGraphSource),
    hGraphMeas.image_of_continuousOn_injOn (e.continuousOn.mono hGraphSource) (e.injOn.mono hGraphSource)⟩

/-- Whole plaques are connected and Borel. -/
theorem IsGoodBoxFamily.isConnected_measurableSet_plaqueOf [BorelSpace M]
    (hB : IsGoodBoxFamily C τ ε D γ l r ξ B) (hξ : 0 < ξ) {i : Fin B.N} {z : M}
    (hz : z ∈ B.goodCenters C ξ r l τ i) :
    IsConnected (B.plaqueOf C ξ r τ i z) ∧ MeasurableSet (B.plaqueOf C ξ r τ i z) :=
  let h := hB.isPathConnected_measurableSet_plaqueOf hξ hz
  ⟨h.1.isConnected, h.2⟩

/-- A complete plaque contains an anchor for every terminal unstable label,
joined to the reference by a path within the plaque. -/
theorem IsGoodBoxFamily.exists_plaqueOf_path_to_label [BorelSpace M]
    (hB : IsGoodBoxFamily C τ ε D γ l r ξ B) (hξ : 0 < ξ) {i : Fin B.N} {z x : M}
    (hz : z ∈ B.goodCenters C ξ r l τ i) (hx : x ∈ B.plaqueOf C ξ r τ i z)
    {a : Eu du} (ha : a ∈ chartCube (B.c i).1 ξ) :
    ∃ y ∈ B.plaqueOf C ξ r τ i z, ((C.chart (B.z i)).symm y).1 = a ∧
      ∃ ζ : Path x y, range ζ ⊆ B.plaqueOf C ξ r τ i z := by
  obtain ⟨_, g, _, _, hGraph⟩ := hB.plaque_graph i z hz
  have hMem : (a, g a) ∈ (C.chart (B.z i)).symm '' B.plaqueOf C ξ r τ i z := by
    rw [hGraph]
    exact ⟨ha, rfl⟩
  obtain ⟨y, hy, hEq⟩ := hMem
  have hPath := (hB.isPathConnected_measurableSet_plaqueOf hξ hz).1.joinedIn x hx y hy
  exact ⟨y, hy, congrArg Prod.fst hEq, hPath.somePath, range_subset_iff.mpr hPath.somePath_mem⟩

/-- Every good terminal box has ambient diameter at most a constant times its
unstable width. Apply this before contracting a terminal crossing. -/
theorem IsGoodBoxFamily.dist_le_of_mem_box (hB : IsGoodBoxFamily C τ ε D γ l r ξ B)
    (hτ : 0 < τ) (hr : 0 < r) (hrξ : r ≤ ξ) {i : Fin B.N} {x y : M}
    (hx : x ∈ B.box C ξ r i) (hy : y ∈ B.box C ξ r i) : dist x y ≤ 2 * τ⁻¹ * ξ := by
  obtain ⟨p, hp, rfl⟩ := hx
  obtain ⟨q, hq, rfl⟩ := hy
  have hRadius (z : Coord du ds) (hz : z ∈ B.hat ξ r i) : dist z (B.c i) ≤ ξ := by
    change z ∈ chartCube (B.c i).1 ξ ×ˢ chartCube (B.c i).2 r at hz
    have hu := mem_ball.mp (chartCube_subset_ball _ (hr.trans_le hrξ) hz.1)
    have hs := mem_ball.mp (chartCube_subset_ball _ hr hz.2)
    exact max_le hu.le (hs.le.trans hrξ)
  have hD : dist p q ≤ 2 * ξ :=
    (dist_triangle_right p q (B.c i)).trans (by linarith only [hRadius p hp, hRadius q hq])
  calc
    _ ≤ (C.rad (B.z i))⁻¹ * dist p q := C.dist_chart_le _ (hB.center_mem i).1
      p (hB.hat_subset i hp) q (hB.hat_subset i hq)
    _ ≤ τ⁻¹ * (2 * ξ) := mul_le_mul (inv_anti₀ hτ (hB.center_mem i).2) hD dist_nonneg
      (inv_nonneg.mpr hτ.le)
    _ = _ := by ring

/-- The local plaque representative of a good box can be truncated to a radius
proportional to the unstable width. This is the radius used in (U2). -/
theorem exists_lemma52_plaque_radius_bound (lam : ℝ) (hlam : 0 < lam) :
    ∃ δ₀ > 0, ∀ δ ∈ Ioo 0 δ₀, ∀ (T : M ≃ₜ M) (μ : Measure M) (du ds : ℕ)
      (C : LyapunovCharts T μ lam δ du ds), ∀ τ > 0, ∃ Λ > 0,
      ∀ {ε D γ l r ξ : ℝ} {B : BoxFamily M du ds},
        IsGoodBoxFamily C τ ε D γ l r ξ B → 0 < r → r ≤ ξ →
        ∀ i, ∀ z ∈ B.goodCenters C ξ r l τ i,
          B.plaqueOf C ξ r τ i z ⊆ C.localUnstable z (Λ * ξ) := by
  obtain ⟨δ₀, hδ₀, hChart⟩ := unstable_manifold_theorem_proof (M := M) lam hlam
  refine ⟨δ₀, hδ₀, ?_⟩
  intro δ hδ T μ du ds C τ hτ
  refine ⟨2 * τ⁻¹ ^ 2 + 1, by positivity, ?_⟩
  intro ε D γ l r ξ B hB hr hrξ i z hz x hx
  have hZBox : z ∈ B.box C ξ r i := by
    obtain ⟨a, ha, rfl⟩ := hz.1
    exact ⟨a, ha.1, rfl⟩
  obtain ⟨_, _, _, hGraph⟩ := hChart δ hδ T μ du ds C
  obtain ⟨g, hG, hg₀, _, hgLip, _, _⟩ := hGraph z hz.2.1
  obtain ⟨p, ⟨hp, hpτ⟩, hpx⟩ := hx.1
  have hpEq : p.2 = g p.1 := by rw [hG] at hp; exact hp
  have hpNorm : ‖p‖ = ‖p.1‖ := by
    change max ‖p.1‖ ‖p.2‖ = ‖p.1‖
    apply max_eq_left
    simpa only [hpEq, hg₀, dist_zero_right, NNReal.coe_one, one_mul] using hgLip.dist_le_mul p.1 0
  have hpBall : p ∈ ball 0 (C.rad z) := by
    rw [mem_ball_zero_iff, hpNorm]
    exact hpτ.trans_le hz.2.2
  have hRead := C.dist_le_chart z hz.2.1 p hpBall 0 (mem_ball_self (C.rad_pos _ hz.2.1))
  rw [dist_zero_right, hpx, C.chart_zero z hz.2.1, dist_comm] at hRead
  have hWidth : ‖p‖ ≤ 2 * τ⁻¹ ^ 2 * ξ := by
    calc
      _ ≤ (C.rad z)⁻¹ * dist z x := hRead
      _ ≤ τ⁻¹ * (2 * τ⁻¹ * ξ) := mul_le_mul (inv_anti₀ hτ hz.2.2)
        (hB.dist_le_of_mem_box hτ hr hrξ hZBox hx.2) dist_nonneg (inv_nonneg.mpr hτ.le)
      _ = _ := by ring
  refine ⟨p, ⟨hp, ?_⟩, hpx⟩
  rw [← hpNorm]
  exact hWidth.trans_lt (by nlinarith only [hr.trans_le hrξ])

/-- The intrinsic diameter in (U2) follows from containment in an intrinsic
ball of the assembled unstable leaf, as supplied by a13. -/
theorem intrinsic_edist_le_of_subset_leafBall
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {X : Type*} [MetricSpace X] [ChartedSpace H X]
    [RiemannianBundle (fun x : X ↦ TangentSpace I x)]
    {β : ℝ} (L : Pesin.ImmersedLeaf I X β) {W : Set X} {r : ℝ} (hr : 0 ≤ r)
    (hW : W ⊆ L.ball r) {a b : EuclideanSpace ℝ (Fin L.dim)}
    (ha : L.param a ∈ W) (hb : L.param b ∈ W) : L.edist a b ≤ ENNReal.ofReal (2 * r) := by
  have hRad (c : EuclideanSpace ℝ (Fin L.dim)) (hc : L.param c ∈ W) :
      L.edist 0 c ≤ ENNReal.ofReal r := by
    obtain ⟨c', hc', hEq⟩ := hW hc
    have heq := L.injective hEq
    subst c'
    exact hc'.le
  calc
    _ ≤ L.edist a 0 + L.edist 0 b := L.edist_triangle a 0 b
    _ ≤ ENNReal.ofReal r + ENNReal.ofReal r := add_le_add ((L.edist_comm a 0).le.trans (hRad a ha)) (hRad b hb)
    _ = _ := by rw [two_mul, ENNReal.ofReal_add hr hr]

/-- Contract a terminal plaque while retaining its initial radius in the bound.
This gives the width of the boundary band enclosing partial crossings. -/
theorem exists_lemma52_pulledBack_diameter_bound (lam : ℝ) (hlam : 0 < lam) :
    ∃ δ₀ > 0, ∀ δ ∈ Ioo 0 δ₀, ∀ (T : M ≃ₜ M) (μ : Measure M) (du ds : ℕ)
      (C : LyapunovCharts T μ lam δ du ds), ∀ τ > 0, ∀ z ∈ C.pesinSet τ,
      ∀ (W : Set M), W ⊆ C.localUnstable z (Real.exp (-δ) * C.rad z) →
      ∀ r : ℝ, (∀ x ∈ W, dist z x ≤ r) → ∀ (n : ℕ) (x y : M), x ∈ W → y ∈ W →
        dist ((⇑T.symm)^[n] x) ((⇑T.symm)^[n] y) ≤
          (2 * τ⁻¹ ^ 2) * (Real.exp (-(lam / 2 * n)) * r) := by
  obtain ⟨δ₀, hδ₀, hCon⟩ := unstable_contraction_small (M := M) lam hlam
  refine ⟨δ₀, hδ₀, ?_⟩
  intro δ hδ T μ du ds C τ hτ z hz W hW r hR n x y hx hy
  have hInv : (C.rad z)⁻¹ ^ 2 ≤ τ⁻¹ ^ 2 :=
    pow_le_pow_left₀ (inv_nonneg.mpr (hτ.le.trans hz.2)) (inv_anti₀ hτ hz.2) 2
  have hTerm (u : M) (hu : u ∈ W) : dist ((⇑T.symm)^[n] z) ((⇑T.symm)^[n] u) ≤
      τ⁻¹ ^ 2 * Real.exp (-(lam / 2 * n)) * r := by
    rw [← neg_mul]
    exact (hCon δ hδ T μ du ds C z hz.1 u (hW hu) n).trans
      (mul_le_mul (mul_le_mul_of_nonneg_right hInv (Real.exp_nonneg _))
        (hR u hu) dist_nonneg (by positivity))
  calc
    _ ≤ dist ((⇑T.symm)^[n] x) ((⇑T.symm)^[n] z) +
        dist ((⇑T.symm)^[n] z) ((⇑T.symm)^[n] y) := dist_triangle _ _ _
    _ ≤ _ + _ := add_le_add ((dist_comm _ _).le.trans (hTerm x hx)) (hTerm y hy)
    _ = _ := by ring

/-- The preimage of a terminal plaque stays within a distance proportional
to its width times the backward contraction factor. -/
theorem exists_lemma52_pulledBack_plaque_bound (lam : ℝ) (hlam : 0 < lam) :
    ∃ δ₀ > 0, ∀ δ ∈ Ioo 0 δ₀, ∀ (T : M ≃ₜ M) (μ : Measure M) (du ds : ℕ)
      (C : LyapunovCharts T μ lam δ du ds), ∀ τ > 0, ∃ Λ > 0,
      ∀ {ε D γ l r ξ : ℝ} {B : BoxFamily M du ds}, IsGoodBoxFamily C τ ε D γ l r ξ B →
        0 < r → r ≤ ξ → Λ * ξ ≤ Real.exp (-δ) * τ →
        ∀ i, ∀ z ∈ B.goodCenters C ξ r l τ i, ∀ y ∈ B.plaqueOf C ξ r τ i z, ∀ n : ℕ,
        dist ((⇑T.symm)^[n] y) ((⇑T.symm)^[n] z) ≤
          (2 * τ⁻¹ ^ 3) * (Real.exp (-(lam / 2 * n)) * ξ) := by
  obtain ⟨δ₁, hδ₁, hR⟩ := exists_lemma52_plaque_radius_bound (M := M) lam hlam
  obtain ⟨δ₂, hδ₂, hBack⟩ := unstable_contraction_small (M := M) lam hlam
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
  intro δ hδ T μ du ds C τ hτ
  obtain ⟨Λ, hΛ, hRad⟩ := hR δ ⟨hδ.1, hδ.2.trans_le (min_le_left _ _)⟩ T μ du ds C τ hτ
  refine ⟨Λ, hΛ, ?_⟩
  intro ε D γ l r ξ B hB hr hrξ hξ i z hz y hy n
  have hzBox : z ∈ B.box C ξ r i := by
    obtain ⟨p, hp, rfl⟩ := hz.1
    exact ⟨p, hp.1, rfl⟩
  obtain ⟨p, hp, rfl⟩ := hRad hB hr hrξ i z hz hy
  have hPy : C.chart z p ∈ C.localUnstable z (Real.exp (-δ) * C.rad z) :=
    ⟨p, ⟨hp.1, hp.2.trans_le (hξ.trans (mul_le_mul_of_nonneg_left hz.2.2 (Real.exp_pos _).le))⟩, rfl⟩
  have hInv : (C.rad z)⁻¹ ^ 2 ≤ τ⁻¹ ^ 2 :=
    pow_le_pow_left₀ (inv_nonneg.mpr (hτ.le.trans hz.2.2)) (inv_anti₀ hτ hz.2.2) 2
  rw [dist_comm]
  calc
    _ ≤ (C.rad z)⁻¹ ^ 2 * Real.exp (-(lam / 2) * n) * dist z (C.chart z p) :=
      hBack δ ⟨hδ.1, hδ.2.trans_le (min_le_right _ _)⟩ T μ du ds C z hz.2.1 _ hPy n
    _ ≤ τ⁻¹ ^ 2 * Real.exp (-(lam / 2) * n) * (2 * τ⁻¹ * ξ) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hInv (Real.exp_pos _).le)
        (hB.dist_le_of_mem_box hτ hr hrξ hzBox hy.2) dist_nonneg (by positivity)
    _ = _ := by rw [neg_mul]; ring

/-- On a small neighbourhood, the uniform backward contraction bound on a
leaf ball can be made to have an arbitrarily small prefactor at a slower rate. -/
theorem exists_ball_uniform_backward_close_of_rate {X : Type*} [MetricSpace X]
    (F : X ≃ₜ X) (x : X) (S : Set X) {q κ D K : ℝ} (hκ : κ < q) (hD : 0 < D)
    (hRate : ∀ y ∈ S, ∀ n : ℕ,
      dist ((⇑F.symm)^[n] x) ((⇑F.symm)^[n] y) ≤ K * Real.exp (-(q * n))) :
    ∃ r > 0, ∀ y ∈ S ∩ ball x r, ∀ n : ℕ,
      dist ((⇑F.symm)^[n] x) ((⇑F.symm)^[n] y) ≤ D * Real.exp (-(κ * n)) := by
  have hTail : Tendsto (fun n : ℕ => K * Real.exp (-((q - κ) * n))) atTop (𝓝 0) := by
    have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop (sub_pos.mpr hκ))
    simpa only [Function.comp_def, mul_zero] using h.const_mul K
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hTail.eventually_lt_const hD)
  have hFinite : ∀ᶠ y in 𝓝 x, ∀ n ∈ Finset.range N,
      dist ((⇑F.symm)^[n] x) ((⇑F.symm)^[n] y) < D * Real.exp (-(κ * n)) := by
    apply (eventually_all_finset _).mpr
    intro n _
    have h : ContinuousAt (fun y => dist ((⇑F.symm)^[n] x) ((⇑F.symm)^[n] y)) x :=
      continuousAt_const.dist (F.symm.continuous.iterate n).continuousAt
    exact h.eventually_lt_const (by simpa only [dist_self] using mul_pos hD (Real.exp_pos (-(κ * n))))
  obtain ⟨r, hr, hBall⟩ := Metric.mem_nhds_iff.mp hFinite
  refine ⟨r, hr, fun y hy n => ?_⟩
  by_cases hn : N ≤ n
  · have hExp : Real.exp (-(q * n)) = Real.exp (-((q - κ) * n)) * Real.exp (-(κ * n)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc
      _ ≤ K * Real.exp (-(q * n)) := hRate y hy.1 n
      _ = (K * Real.exp (-((q - κ) * n))) * Real.exp (-(κ * n)) := by rw [hExp, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right (hN n hn).le (Real.exp_nonneg _)
  · exact (hBall hy.2 n (Finset.mem_range.mpr (Nat.lt_of_not_ge hn))).le

set_option synthInstance.maxHeartbeats 150000 in
/-- Initial membership in a chart plaque follows from small backward distance
at an admissible rate. The chart graph improves this rate to `lam / 2`. -/
theorem mem_localUnstable_of_admissible_backward_dist
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
    (C : LyapunovCharts T μ lam δ du ds) {κ Q : ℝ} (hτ : 0 < τ)
    (hδ : 0 ≤ δ) (hκ : 2 * δ ≤ κ) (hQ : 0 ≤ Q) (hSmall : Q < τ ^ 2 / 4)
    (hcs : Real.exp δ + δ < Real.exp (κ - δ))
    (hu : Real.exp ((κ - δ) - (lam - δ)) + δ * Real.exp (-(κ - δ)) < 1)
    (hGap : Real.exp δ + 3 * δ < Real.exp (lam - δ))
    (hRate : Real.exp (lam / 2) ≤ Real.exp (lam - δ) - δ)
    {z w : M} (hz : z ∈ C.pesinSet τ)
    (hNear : ∀ n : ℕ, dist ((⇑T.symm)^[n] z) ((⇑T.symm)^[n] w) ≤ Q * Real.exp (-(κ * n))) :
    w ∈ C.localUnstable z τ := by
  let X (n : ℕ) := (⇑T.symm)^[n] z
  let Y (n : ℕ) := (⇑T.symm)^[n] w
  have hReg (n : ℕ) : X n ∈ C.reg := C.symm_iterate_mem_reg hz.1 n
  have hRad (n : ℕ) : Real.exp (-δ * n) * τ ≤ C.rad (X n) :=
    (mul_le_mul_of_nonneg_left hz.2 (Real.exp_pos _).le).trans (C.rad_symm_iterate_lower hz.1 n)
  have hIn (n : ℕ) : Y n ∈ ball (X n) (C.rad (X n) ^ 2) := by
    rw [mem_ball, dist_comm]
    have hExp : Real.exp (-(κ * n)) ≤ Real.exp (-(2 * δ * n)) :=
      Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hκ (Nat.cast_nonneg n)))
    calc
      _ ≤ Q * Real.exp (-(κ * n)) := hNear n
      _ ≤ Q * Real.exp (-(2 * δ * n)) := mul_le_mul_of_nonneg_left hExp hQ
      _ < τ ^ 2 * Real.exp (-(2 * δ * n)) :=
        mul_lt_mul_of_pos_right (hSmall.trans_le (by nlinarith [sq_nonneg τ])) (Real.exp_pos _)
      _ = (Real.exp (-δ * n) * τ) ^ 2 := by
        rw [mul_pow, pow_two (Real.exp _), ← Real.exp_add]
        rw [show -δ * (n : ℝ) + -δ * n = -(2 * δ * n) by ring, mul_comm]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (hRad n) 2
  choose u huBall huRead using fun n => ball_rad_sq_subset_chart_image (I := I) C (hReg n) (hIn n)
  have hBound (n : ℕ) : ‖u n‖ ≤ (τ⁻¹ * Q) * Real.exp (-((κ - δ) * n)) := by
    have h := C.dist_le_chart _ (hReg n) (u n) (huBall n) 0 (mem_ball_self (C.rad_pos _ (hReg n)))
    rw [dist_zero_right, huRead n, C.chart_zero _ (hReg n), dist_comm] at h
    calc
      _ ≤ (C.rad (X n))⁻¹ * dist (X n) (Y n) := h
      _ ≤ (τ⁻¹ * Real.exp (δ * n)) * (Q * Real.exp (-(κ * n))) :=
        mul_le_mul (inv_rad_symm_iterate_le C hτ hz n) (hNear n) dist_nonneg (by positivity)
      _ = _ := by
        rw [show (τ⁻¹ * Real.exp (δ * n)) * (Q * Real.exp (-(κ * n))) =
          (τ⁻¹ * Q) * (Real.exp (δ * n) * Real.exp (-(κ * n))) by ring, ← Real.exp_add]
        congr 2
        ring
  have hChartDecay : u 0 ∈ C.chartUnstableAtRate z (κ - δ) := by
    refine ⟨τ⁻¹ * Q, fun n => ?_⟩
    rw [bwd_eq_of_read_in_ball C hz.1 huBall huRead n]
    exact hBound n
  have hUnstable : u 0 ∈ C.chartUnstable z :=
    chartUnstableAtRate_subset_of_admissible C hz.1 hδ hcs hu hGap hRate hChartDecay
  have hNorm : ‖u 0‖ ≤ τ⁻¹ * Q := by simpa only [Nat.cast_zero, mul_zero, neg_zero,
    Real.exp_zero, mul_one] using hBound 0
  have hQT : τ⁻¹ * Q < τ := by
    calc
      _ < τ⁻¹ * (τ ^ 2 / 4) := mul_lt_mul_of_pos_left hSmall (inv_pos.mpr hτ)
      _ = τ / 4 := by field_simp
      _ ≤ _ := by linarith
  exact ⟨u 0, ⟨hUnstable, ((norm_fst_le _).trans hNorm).trans_lt hQT⟩, huRead 0⟩

set_option synthInstance.maxHeartbeats 150000 in
/-- The whole plaque contains an intrinsic neighbourhood of every point with
the given leaf-ball contraction. Shrinking the ball preserves the box condition
and leaves enough room in the backward-distance bound of the plaque centre. -/
theorem intrinsicNhd_of_localUnstable_inter_open
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
    (C : LyapunovCharts T μ lam δ du ds) {κ q A K R : ℝ} (hτ : 0 < τ)
    (hδ : 0 ≤ δ) (hκ : 2 * δ ≤ κ) (hκq : κ < q) (hA : 0 ≤ A) (hSmall : A < τ ^ 2 / 4)
    (hcs : Real.exp δ + δ < Real.exp (κ - δ))
    (hu : Real.exp ((κ - δ) - (lam - δ)) + δ * Real.exp (-(κ - δ)) < 1)
    (hGap : Real.exp δ + 3 * δ < Real.exp (lam - δ))
    (hRate : Real.exp (lam / 2) ≤ Real.exp (lam - δ) - δ)
    {z x : M} (hz : z ∈ C.pesinSet τ) {U : Set M} (hU : IsOpen U) (hx : x ∈ U)
    (hAnchor : ∀ n : ℕ, dist ((⇑T.symm)^[n] z) ((⇑T.symm)^[n] x) ≤ A * Real.exp (-(κ * n)))
    {β : ℝ} (L : Pesin.ImmersedLeaf I M β) (hL : L.param 0 = x) (hR : 0 < R)
    (hLeaf : ∀ y ∈ L.ball R, ∀ n : ℕ,
      dist ((⇑T.symm)^[n] x) ((⇑T.symm)^[n] y) ≤ K * Real.exp (-(q * n))) :
    L.IsIntrinsicNhd (C.localUnstable z τ ∩ U) := by
  let B := (τ ^ 2 / 4 - A) / 2
  have hB : 0 < B := half_pos (sub_pos.mpr hSmall)
  have hBudget : A + B < τ ^ 2 / 4 := by dsimp [B]; linarith
  obtain ⟨s, hs, hUniform⟩ := exists_ball_uniform_backward_close_of_rate T x (L.ball R) hκq hB hLeaf
  obtain ⟨t, ht, hInside⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx)
  let r := min R (min s t)
  refine ⟨r, lt_min hR (lt_min hs ht), ?_⟩
  intro y hy
  have hyR : y ∈ L.ball R := L.ball_mono (min_le_left _ _) hy
  obtain ⟨a, ha, rfl⟩ := hy
  have hDist : dist (L.param a) x < r := by
    have hLe := L.edist_param_le (I := I) 0 a
    rw [hL, edist_comm x, edist_dist] at hLe
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg).mp (hLe.trans_lt ha)
  have hys : L.param a ∈ ball x s :=
    mem_ball.mpr (hDist.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hyt : L.param a ∈ ball x t :=
    mem_ball.mpr (hDist.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨mem_localUnstable_of_admissible_backward_dist (I := I) C hτ hδ hκ
    (add_nonneg hA hB.le) hBudget hcs hu hGap hRate hz ?_, hInside hyt⟩
  intro n
  calc
    _ ≤ dist ((⇑T.symm)^[n] z) ((⇑T.symm)^[n] x) +
        dist ((⇑T.symm)^[n] x) ((⇑T.symm)^[n] (L.param a)) := dist_triangle _ _ _
    _ ≤ A * Real.exp (-(κ * n)) + B * Real.exp (-(κ * n)) :=
      add_le_add (hAnchor n) (hUniform _ ⟨hyR, hys⟩ n)
    _ = _ := by rw [add_mul]

/-- The slower rate `lam / 4` is admissible uniformly for sufficiently fine
charts. The leaf-ball contraction is available at the faster rate `lam / 2`. -/
theorem exists_lemma52_recognition_precision {lam : ℝ} (hlam : 0 < lam) :
    ∃ δ₀ > 0, ∀ δ ∈ Ioo 0 δ₀,
      2 * δ ≤ lam / 4 ∧
      Real.exp δ + δ < Real.exp (lam / 4 - δ) ∧
      Real.exp ((lam / 4 - δ) - (lam - δ)) + δ * Real.exp (-(lam / 4 - δ)) < 1 ∧
      Real.exp δ + 3 * δ < Real.exp (lam - δ) ∧
      Real.exp (lam / 2) ≤ Real.exp (lam - δ) - δ := by
  have hSmall : ∀ᶠ δ : ℝ in 𝓝 0, 2 * δ ≤ lam / 4 := by
    have h := Iio_mem_nhds (show (0 : ℝ) < lam / 8 by positivity)
    filter_upwards [h] with δ hδ
    exact le_of_lt (show 2 * δ < lam / 4 by linarith only [mem_Iio.mp hδ])
  have hcs : ∀ᶠ δ : ℝ in 𝓝 0, Real.exp δ + δ < Real.exp (lam / 4 - δ) := by
    have h₁ : ContinuousAt (fun δ : ℝ => Real.exp δ + δ) 0 := by fun_prop
    have h₂ : ContinuousAt (fun δ : ℝ => Real.exp (lam / 4 - δ)) 0 := by fun_prop
    exact h₁.eventually_lt h₂ (by simpa using Real.one_lt_exp_iff.mpr (show 0 < lam / 4 by positivity))
  have hu : ∀ᶠ δ : ℝ in 𝓝 0,
      Real.exp ((lam / 4 - δ) - (lam - δ)) + δ * Real.exp (-(lam / 4 - δ)) < 1 := by
    have h : ContinuousAt (fun δ : ℝ =>
        Real.exp ((lam / 4 - δ) - (lam - δ)) + δ * Real.exp (-(lam / 4 - δ))) 0 := by fun_prop
    exact h.eventually_lt_const (by
      simp only [sub_zero, zero_mul, add_zero, Real.exp_lt_one_iff]
      linarith)
  have hGap : ∀ᶠ δ : ℝ in 𝓝 0, Real.exp δ + 3 * δ < Real.exp (lam - δ) := by
    have h₁ : ContinuousAt (fun δ : ℝ => Real.exp δ + 3 * δ) 0 := by fun_prop
    have h₂ : ContinuousAt (fun δ : ℝ => Real.exp (lam - δ)) 0 := by fun_prop
    exact h₁.eventually_lt h₂ (by simpa using Real.one_lt_exp_iff.mpr hlam)
  have hRate : ∀ᶠ δ : ℝ in 𝓝 0, Real.exp (lam / 2) ≤ Real.exp (lam - δ) - δ := by
    have h : ContinuousAt (fun δ : ℝ => Real.exp (lam - δ) - δ) 0 := by fun_prop
    exact (continuousAt_const.eventually_lt h (by simp [Real.exp_lt_exp, half_lt_self hlam])).mono
      (fun _ hi => hi.le)
  obtain ⟨t, ht, hBall⟩ := Metric.mem_nhds_iff.mp (hSmall.and (hcs.and (hu.and (hGap.and hRate))))
  refine ⟨t, ht, fun δ hδ => hBall ?_⟩
  rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_pos hδ.1]
  exact hδ.2

end RenormalisationCLT.Pesin.Maldonado
