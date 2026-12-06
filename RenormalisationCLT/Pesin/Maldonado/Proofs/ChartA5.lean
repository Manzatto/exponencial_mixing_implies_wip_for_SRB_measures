import RenormalisationCLT.Pesin.Maldonado.Basic
import RenormalisationCLT.Manifold.ChartOpenness
import RenormalisationCLT.Pesin.Unstable.AffineCoordinates
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! Local reparametrization of a horizontal graph after a change of chart. -/

open Set Filter Topology Metric MeasureTheory
open scoped ContDiff

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado

variable {du ds : ℕ}

/-- Where the horizontal derivative of the transformed parametrization is invertible,
the image of a horizontal graph is again a graph on a neighborhood of the image point. -/
private theorem exists_graph_reparametrization_with_derivative {F : Coord du ds → Coord du ds}
    {η : Eu du → Eu ds} {a : Eu du} {ξ : ℝ}
    (hF : ContDiffAt ℝ 1 F (a, η a)) (hη : ContDiffAt ℝ 1 η a) (hξ : 0 < ξ)
    {D : Eu du ≃L[ℝ] Eu du}
    (hD : HasFDerivAt (fun u => (F (u, η u)).1) (D : Eu du →L[ℝ] Eu du) a)
    {L : Eu du →L[ℝ] Eu ds}
    (hL : HasFDerivAt (fun u => (F (u, η u)).2) L a) :
    ∃ η' : Eu du → Eu ds, ∃ r > 0,
      η' (F (a, η a)).1 = (F (a, η a)).2 ∧
      ContDiffAt ℝ 1 η' (F (a, η a)).1 ∧
      HasFDerivAt η' (L.comp (D.symm : Eu du →L[ℝ] Eu du)) (F (a, η a)).1 ∧
      ContDiffOn ℝ 1 η' (ball (F (a, η a)).1 r) ∧
      ∀ b ∈ ball (F (a, η a)).1 r, ((b, η' b) : Coord du ds) ∈ F '' hGraph (a, η a) ξ η := by
  let G : Eu du → Coord du ds := fun u => F (u, η u)
  have hG : ContDiffAt ℝ 1 G a := hF.comp a (contDiffAt_id.prodMk hη)
  let H : Eu du → Eu du := fun u => (G u).1
  have hH : ContDiffAt ℝ 1 H a := hG.fst
  let e := hH.toOpenPartialHomeomorph H hD one_ne_zero
  have hea : a ∈ e.source := hH.mem_toOpenPartialHomeomorph_source hD one_ne_zero
  have heb : H a ∈ e.target := e.map_source hea
  have hb : e.symm (H a) = a := e.left_inv hea
  have heInv : ContDiffAt ℝ 1 (e.symm : Eu du → Eu du) (H a) :=
    hH.to_localInverse hD one_ne_zero
  let η' : Eu du → Eu ds := fun b => (G (e.symm b)).2
  have heInvDeriv : HasFDerivAt (e.symm : Eu du → Eu du) (D.symm : Eu du →L[ℝ] Eu du)
      (H a) :=
    ((hH.hasStrictFDerivAt hD one_ne_zero).to_localInverse).hasFDerivAt
  have hη'Deriv : HasFDerivAt η' (L.comp (D.symm : Eu du →L[ℝ] Eu du)) (H a) := by
    have h : HasFDerivAt (fun u => (G u).2) L (e.symm (H a)) := by
      rw [hb]
      exact hL
    exact h.comp (H a) heInvDeriv
  have hη' : ContDiffAt ℝ 1 η' (H a) := by
    have h := hG.snd
    rw [← hb] at h
    exact h.comp (H a) heInv
  have hloc : ∃ k > 0, ContDiffOn ℝ 1 η' (ball (H a) k) := by
    obtain ⟨U, hU, hUd⟩ := hη'.contDiffOn (m := 1) le_rfl (by norm_num)
    obtain ⟨k, hk, hkU⟩ := Metric.mem_nhds_iff.mp hU
    exact ⟨k, hk, hUd.mono hkU⟩
  obtain ⟨k, hk, hd⟩ := hloc
  have ht : e.target ∈ 𝓝 (H a) := e.open_target.mem_nhds heb
  let ξ' := ξ / Real.sqrt (Fintype.card (Fin du) + 1)
  have hξ' : 0 < ξ' := div_pos hξ (Real.sqrt_pos.2 (by positivity))
  have hp : e.symm ⁻¹' ball a ξ' ∈ 𝓝 (H a) := by
    apply heInv.continuousAt.preimage_mem_nhds
    rw [hb]
    exact ball_mem_nhds a hξ'
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (inter_mem (ball_mem_nhds (H a) hk) (inter_mem ht hp))
  have hrsub : ball (H a) r ⊆ ball (H a) k := hsub.trans inter_subset_left
  refine ⟨η', r, hr, ?_, hη', hη'Deriv, hd.mono hrsub, ?_⟩
  · change (G (e.symm (H a))).2 = (G a).2
    rw [hb]
  · intro b hbr
    obtain ⟨_, hbt, hbx⟩ := hsub hbr
    have hright : H (e.symm b) = b := e.right_inv hbt
    refine ⟨(e.symm b, η (e.symm b)), ⟨?_, rfl⟩, Prod.ext hright rfl⟩
    exact ball_subset_euclideanCube a ξ' hbx


/-- A graph over the horizontal coordinate near a point where the horizontal
derivative of its parametrization is invertible. -/
theorem exists_graph_reparametrization {F : Coord du ds → Coord du ds}
    {η : Eu du → Eu ds} {a : Eu du} {ξ : ℝ}
    (hF : ContDiffAt ℝ 1 F (a, η a)) (hη : ContDiffAt ℝ 1 η a) (hξ : 0 < ξ)
    {D : Eu du ≃L[ℝ] Eu du}
    (hD : HasFDerivAt (fun u => (F (u, η u)).1) (D : Eu du →L[ℝ] Eu du) a) :
    ∃ η' : Eu du → Eu ds, ∃ r > 0,
      η' (F (a, η a)).1 = (F (a, η a)).2 ∧
      ContDiffOn ℝ 1 η' (ball (F (a, η a)).1 r) ∧
      ∀ b ∈ ball (F (a, η a)).1 r, ((b, η' b) : Coord du ds) ∈ F '' hGraph (a, η a) ξ η := by
  have hG : ContDiffAt ℝ 1 (fun u => (F (u, η u)).2) a :=
    (hF.comp a (contDiffAt_id.prodMk hη)).snd
  obtain ⟨η', r, hr, hzero, _, _, hSmooth, hImage⟩ :=
    exists_graph_reparametrization_with_derivative hF hη hξ hD
      (hG.differentiableAt one_ne_zero).hasFDerivAt
  exact ⟨η', r, hr, hzero, hSmooth, hImage⟩

set_option synthInstance.maxHeartbeats 120000 in
/-- The horizontal derivative is invertible for a sufficiently small perturbation. -/
private theorem invertible_horizontal_derivative {F : Coord du ds → Coord du ds}
    {η : Eu du → Eu ds} {a : Eu du}
    (hF : ContDiffAt ℝ 1 F (a, η a)) (hη : ContDiffAt ℝ 1 η a)
    (hclose : ‖fderiv ℝ F (a, η a) - ContinuousLinearMap.id ℝ (Coord du ds)‖ *
      (1 + ‖fderiv ℝ η a‖) < 1) :
    ∃ D : Eu du ≃L[ℝ] Eu du,
      (D : Eu du →L[ℝ] Eu du) =
        ContinuousLinearMap.fst ℝ (Eu du) (Eu ds) ∘L
          fderiv ℝ F (a, η a) ∘L graphCLM (fderiv ℝ η a) ∧
      HasFDerivAt (fun u => (F (u, η u)).1) (D : Eu du →L[ℝ] Eu du) a := by
  let L := fderiv ℝ η a
  let df := fderiv ℝ F (a, η a)
  let p := ContinuousLinearMap.fst ℝ (Eu du) (Eu ds)
  let J := graphCLM L
  let D := p ∘L df ∘L J
  have hJ : ‖J‖ ≤ 1 + ‖L‖ := by
    rw [show J = (ContinuousLinearMap.id ℝ (Eu du)).prod L from rfl,
      ContinuousLinearMap.opNorm_prod, Prod.norm_def, max_le_iff]
    constructor
    · exact ContinuousLinearMap.norm_id_le.trans (le_add_of_nonneg_right (norm_nonneg _))
    · exact le_add_of_nonneg_left zero_le_one
  have hid : p ∘L ContinuousLinearMap.id ℝ (Coord du ds) ∘L J =
      ContinuousLinearMap.id ℝ (Eu du) := by
    apply ContinuousLinearMap.ext
    intro u
    rfl
  have hshift : p ∘L (df - ContinuousLinearMap.id ℝ (Coord du ds)) ∘L J =
      D - ContinuousLinearMap.id ℝ (Eu du) := by
    rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub, hid]
  have hsmall : ‖D - 1‖ < 1 := by
    change ‖D - ContinuousLinearMap.id ℝ (Eu du)‖ < 1
    rw [← hshift]
    refine ((ContinuousLinearMap.opNorm_comp_le _ _).trans ?_).trans_lt hclose
    refine (mul_le_of_le_one_left (norm_nonneg _) (ContinuousLinearMap.norm_fst_le _ _ _)).trans ?_
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    exact mul_le_mul_of_nonneg_left hJ (norm_nonneg _)
  have hInj : Function.Injective D := by
    intro u v huv
    by_contra hne
    have hn : 0 < ‖u - v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have h0 : D (u - v) = 0 := by rw [map_sub, huv, sub_self]
    have hh := (D - 1).le_opNorm (u - v)
    change ‖D (u - v) - (u - v)‖ ≤ ‖D - 1‖ * ‖u - v‖ at hh
    rw [h0, zero_sub, norm_neg] at hh
    exact (not_lt_of_ge hh) (by simpa only [one_mul] using mul_lt_mul_of_pos_right hsmall hn)
  let De := ContinuousLinearEquiv.ofBijective D
    (LinearMap.ker_eq_bot.mpr hInj)
    (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp hInj))
  have hGraph : HasFDerivAt (fun u => (u, η u)) J a :=
    (hasFDerivAt_id a).prodMk ((hη.differentiableAt one_ne_zero).hasFDerivAt)
  have hMap : HasFDerivAt (fun u => (F (u, η u)).1) (De : Eu du →L[ℝ] Eu du) a := by
    rw [ContinuousLinearEquiv.coe_ofBijective]
    exact p.hasFDerivAt.comp a (((hF.differentiableAt one_ne_zero).hasFDerivAt).comp a hGraph)
  exact ⟨De, ContinuousLinearEquiv.coe_ofBijective _ _ _, hMap⟩

/-- A change of coordinates with derivative close to the identity has invertible
horizontal derivative on the graph, as long as the closeness accounts for its slope. -/
theorem exists_graph_reparametrization_of_near_id {F : Coord du ds → Coord du ds}
    {η : Eu du → Eu ds} {a : Eu du} {ξ : ℝ}
    (hF : ContDiffAt ℝ 1 F (a, η a)) (hη : ContDiffAt ℝ 1 η a) (hξ : 0 < ξ)
    (hclose : ‖fderiv ℝ F (a, η a) - ContinuousLinearMap.id ℝ (Coord du ds)‖ *
      (1 + ‖fderiv ℝ η a‖) < 1) :
    ∃ η' : Eu du → Eu ds, ∃ r > 0,
      η' (F (a, η a)).1 = (F (a, η a)).2 ∧
      ContDiffOn ℝ 1 η' (ball (F (a, η a)).1 r) ∧
      ∀ b ∈ ball (F (a, η a)).1 r, ((b, η' b) : Coord du ds) ∈ F '' hGraph (a, η a) ξ η := by
  obtain ⟨D, _, hD⟩ := invertible_horizontal_derivative hF hη hclose
  exact exists_graph_reparametrization hF hη hξ hD

set_option synthInstance.maxHeartbeats 120000 in
/-- Quantitative graph transform near the identity. The ball can be shrunk about the
image of the graph point, on which the slope stays within the stated bound. -/
theorem exists_graph_reparametrization_slope {F : Coord du ds → Coord du ds}
    {η : Eu du → Eu ds} {a : Eu du} {ξ A e : ℝ}
    (hF : ContDiffAt ℝ 1 F (a, η a)) (hη : ContDiffAt ℝ 1 η a) (hξ : 0 < ξ)
    (hA : ‖fderiv ℝ η a‖ ≤ A) (he : 0 < e)
    (hFclose : ‖fderiv ℝ F (a, η a) - ContinuousLinearMap.id ℝ (Coord du ds)‖ ≤ e)
    (hesmall : e * (1 + A) ≤ 1 / 2) :
    ∃ η' : Eu du → Eu ds, ∃ r > 0,
      η' (F (a, η a)).1 = (F (a, η a)).2 ∧
      ContDiffOn ℝ 1 η' (ball (F (a, η a)).1 r) ∧
      ∀ b ∈ ball (F (a, η a)).1 r,
        ((b, η' b) : Coord du ds) ∈ F '' hGraph (a, η a) ξ η ∧
        ‖fderiv ℝ η' b‖ ≤ ‖fderiv ℝ η a‖ + 4 * e * (1 + A)^2 := by
  let L := fderiv ℝ η a
  let df := fderiv ℝ F (a, η a)
  let J := graphCLM L
  let E := (df - ContinuousLinearMap.id ℝ (Coord du ds)) ∘L J
  let p := ContinuousLinearMap.fst ℝ (Eu du) (Eu ds)
  let q := ContinuousLinearMap.snd ℝ (Eu du) (Eu ds)
  have hA0 := (norm_nonneg L).trans hA
  have hJ : ‖J‖ ≤ 1 + A := by
    rw [show J = (ContinuousLinearMap.id ℝ (Eu du)).prod L from rfl,
      ContinuousLinearMap.opNorm_prod, Prod.norm_def, max_le_iff]
    exact ⟨ContinuousLinearMap.norm_id_le.trans (by linarith),
      hA.trans (by linarith)⟩
  have hsmall₀ : ‖df - ContinuousLinearMap.id ℝ (Coord du ds)‖ *
      (1 + ‖L‖) ≤ e * (1 + A) :=
    mul_le_mul hFclose (by gcongr) (by positivity) he.le
  have hsmall : ‖df - ContinuousLinearMap.id ℝ (Coord du ds)‖ * (1 + ‖L‖) < 1 :=
    (hsmall₀.trans hesmall).trans_lt (by norm_num)
  obtain ⟨D, hDeq, hD⟩ := invertible_horizontal_derivative hF hη hsmall
  have hE : ‖E‖ ≤ e * (1 + A) :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul hFclose hJ (norm_nonneg _) he.le)
  have hH : (D : Eu du →L[ℝ] Eu du) - 1 = p ∘L E := by
    rw [hDeq]
    change _ = p ∘L ((df - ContinuousLinearMap.id ℝ (Coord du ds)) ∘L J)
    rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]
    rfl
  have hHnorm : ‖(D : Eu du →L[ℝ] Eu du) - 1‖ ≤ e * (1 + A) := by
    rw [hH]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (ContinuousLinearMap.norm_fst_le _ _ _)).trans hE)
  have hInv : ‖(D.symm : Eu du →L[ℝ] Eu du)‖ ≤ 2 := by
    apply (D.symm : Eu du →L[ℝ] Eu du).opNorm_le_bound (by norm_num)
    intro y
    let x := D.symm y
    change ‖x‖ ≤ 2 * ‖y‖
    have hD1 : D x = y := D.apply_symm_apply y
    have hsplit : x = D x - ((D : Eu du →L[ℝ] Eu du) - 1) x := by simp
    have htriangle : ‖x‖ ≤ ‖y‖ + ‖((D : Eu du →L[ℝ] Eu du) - 1) x‖ := by
      conv_lhs => rw [hsplit]
      rw [hD1]
      exact norm_sub_le _ _
    have hrem : ‖((D : Eu du →L[ℝ] Eu du) - 1) x‖ ≤ (1 / 2) * ‖x‖ :=
      (((D : Eu du →L[ℝ] Eu du) - 1).le_opNorm x).trans
        (mul_le_mul_of_nonneg_right (hHnorm.trans hesmall) (norm_nonneg _))
    linarith
  let S := q ∘L df ∘L J
  have hV : S - L = q ∘L E := by
    change _ = q ∘L ((df - ContinuousLinearMap.id ℝ (Coord du ds)) ∘L J)
    rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]
    rfl
  have hVnorm : ‖S - L‖ ≤ e * (1 + A) := by
    rw [hV]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (ContinuousLinearMap.norm_snd_le _ _ _)).trans hE)
  have hGraph : HasFDerivAt (fun u => (u, η u)) J a :=
    (hasFDerivAt_id a).prodMk ((hη.differentiableAt one_ne_zero).hasFDerivAt)
  have hS : HasFDerivAt (fun u => (F (u, η u)).2) S a :=
    q.hasFDerivAt.comp a ((hF.differentiableAt one_ne_zero).hasFDerivAt.comp a hGraph)
  obtain ⟨η', r, hr, hzero, hC, hDeriv, hSmooth, hImage⟩ :=
    exists_graph_reparametrization_with_derivative hF hη hξ hD hS
  let Q := S.comp (D.symm : Eu du →L[ℝ] Eu du)
  have hQdiff : Q - L =
      ((S - L) - L ∘L ((D : Eu du →L[ℝ] Eu du) - 1)) ∘L
        (D.symm : Eu du →L[ℝ] Eu du) := by
    apply ContinuousLinearMap.ext
    intro v
    simp [Q, D.apply_symm_apply]
  have hh : ‖L ∘L ((D : Eu du →L[ℝ] Eu du) - 1)‖ ≤ A * (e * (1 + A)) :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul hA hHnorm (norm_nonneg _) hA0)
  have hQsmall : ‖Q - L‖ ≤ 2 * e * (1 + A)^2 := by
    rw [hQdiff]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have hmid : ‖(S-L) - L ∘L ((D : Eu du →L[ℝ] Eu du) - 1)‖ ≤
        (1 + A) * (e * (1 + A)) := by
      calc
        _ ≤ ‖S-L‖ + ‖L ∘L ((D : Eu du →L[ℝ] Eu du) - 1)‖ := norm_sub_le _ _
        _ ≤ e * (1 + A) + A * (e * (1 + A)) := add_le_add hVnorm hh
        _ = _ := by ring
    calc
      _ ≤ ((1 + A) * (e * (1 + A))) * 2 :=
        mul_le_mul hmid hInv (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hnormQ : ‖Q‖ ≤ ‖L‖ + 2 * e * (1 + A)^2 := by
    calc
      ‖Q‖ = ‖(Q - L) + L‖ := by rw [sub_add_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (by linarith)
  have hcentre : ‖fderiv ℝ η' (F (a, η a)).1‖ < ‖L‖ + 4 * e * (1 + A)^2 := by
    rw [hDeriv.fderiv]
    change ‖Q‖ < _
    have hpos : 0 < 2 * e * (1 + A)^2 := by positivity
    exact hnormQ.trans_lt (by linarith)
  have hnear : ∀ᶠ b in 𝓝 (F (a, η a)).1,
      ‖fderiv ℝ η' b‖ < ‖L‖ + 4 * e * (1 + A)^2 :=
    (hC.continuousAt_fderiv one_ne_zero).norm.eventually_lt continuousAt_const hcentre
  obtain ⟨r', hr', hsub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (ball_mem_nhds (F (a, η a)).1 hr) hnear)
  exact ⟨η', r', hr', hzero, hSmooth.mono (hsub.trans inter_subset_left),
    fun b hb => ⟨hImage b (hsub hb).1, (hsub hb).2.le⟩⟩

variable {M : Type*} [MetricSpace M] [MeasurableSpace M]

/-- On each Pesin set, nearby Lyapunov charts have coordinate transitions
defined and `C¹` on a common ball. -/
def UniformSmoothChartTransitions {T : M ≃ₜ M} {μ : Measure M} {lam δ : ℝ}
    (C : LyapunovCharts T μ lam δ du ds) : Prop :=
  ∀ τ > 0, ∃ ρ > 0, ∀ p ∈ C.pesinSet τ, ∀ q ∈ C.pesinSet τ, dist p q < ρ →
    ball (0 : Coord du ds) ρ ⊆
      (C.chart p).source ∩ (C.chart p) ⁻¹' (C.chart q).target ∧
    ContDiffOn ℝ 1 ((C.chart q).symm ∘ C.chart p) (ball (0 : Coord du ds) ρ)

/-- Corollary 2.11 for horizontal graphs. The transition is assumed to be `C¹` on
a uniform coordinate ball in each Pesin set. The reparametrization is over a ball
about the image of the graph point. -/
theorem graph_change_coord {T : M ≃ₜ M} {μ : Measure M} {lam δ : ℝ}
    (C : LyapunovCharts T μ lam δ du ds) (hTrans : UniformSmoothChartTransitions C) :
    ∃ τ₁ > 0, ∀ τ ∈ Ioo 0 τ₁, ∀ A > 0, ∃ ε K : ℝ, 0 < ε ∧ 0 < K ∧
      ∀ p ∈ C.pesinSet τ, ∀ q ∈ C.pesinSet τ, dist p q < ε → ∀ ξ r : ℝ, 0 < ξ → ξ < ε →
        0 < r → r < ε → ∀ ηp : Eu du → Eu ds, ContDiff ℝ 1 ηp →
        (∀ a, ‖fderiv ℝ ηp a‖ ≤ A) → (∀ a, ‖a‖ < ξ → ‖ηp a‖ < r) →
        let b₀ := ((C.chart q).symm (C.chart p (0, ηp 0))).1
        ∃ ξ' > 0, ∃ ηq : Eu du → Eu ds, ContDiffOn ℝ 1 ηq (ball b₀ ξ') ∧
          ∀ a ∈ ball b₀ ξ',
            ((a, ηq a) : Coord du ds) ∈ (C.chart q).symm '' (C.chart p '' hGraph 0 ξ ηp) ∧
            ‖fderiv ℝ ηq a‖ ≤ (⨆ b, ‖fderiv ℝ ηp b‖) + K * (dist p q ^ C.α₂ + ξ + r) := by
  obtain ⟨τ₁, hτ₁, hChange⟩ := C.changeCoord
  refine ⟨τ₁, hτ₁, ?_⟩
  intro τ hτ A hA
  obtain ⟨ρ, hρ, hSmooth⟩ := hTrans τ hτ.1
  obtain ⟨Cτ, hCτ⟩ := hChange τ hτ
  let Dτ := max Cτ 1
  have hDτ : 0 < Dτ := zero_lt_one.trans_le (le_max_right _ _)
  let f (t : ℝ) := Dτ * (t ^ C.α₂ + t + t) * (1 + A)
  have hcf : Continuous f :=
    (continuous_const.mul (((Real.continuous_rpow_const C.α₂_pos.le).add
      continuous_id).add continuous_id)).mul continuous_const
  have hf0 : f 0 < 1 / 2 := by
    simp [f, Real.zero_rpow C.α₂_pos.ne']
  have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), f t < 1 / 2 :=
    hcf.continuousAt.eventually_lt continuousAt_const hf0
  obtain ⟨b, hb, hball⟩ := Metric.mem_nhds_iff.mp hnear
  let ε := min (b / 2) (min ρ τ)
  have hε : 0 < ε := lt_min (by linarith) (lt_min hρ hτ.1)
  have hερ : ε ≤ ρ := (min_le_right _ _).trans (min_le_left _ _)
  have hετ : ε ≤ τ := (min_le_right _ _).trans (min_le_right _ _)
  have hεsmall : f ε < 1 / 2 := hball (by
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε]
    exact (min_le_left (b / 2) (min ρ τ)).trans_lt (by linarith))
  let K := 4 * Dτ * (1 + A)^2
  refine ⟨ε, K, hε, by positivity, ?_⟩
  intro p hp q hq hpq ξ r hξ hξε hr hrε ηp hηp hηp' hηpr
  let z₀ : Coord du ds := (0, ηp 0)
  let F : Coord du ds → Coord du ds := (C.chart q).symm ∘ C.chart p
  have hz₀ : ‖z₀‖ < r := by
    simpa [z₀, Prod.norm_def] using hηpr 0 (by simpa using hξ)
  have hF : ContDiffAt ℝ 1 F z₀ :=
    (hSmooth p hp q hq (hpq.trans_le hερ)).2.contDiffAt
      (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (hz₀.trans (hrε.trans_le hερ))))
  have hChange₀ := hCτ p hp.1 q hq.1 hp.2 hq.2 (hpq.trans_le hετ) z₀
    (mem_ball_zero_iff.mpr (hz₀.trans (hrε.trans_le hετ)))
  let e := Dτ * (dist p q ^ C.α₂ + ξ + r)
  have hdist : 0 ≤ dist p q ^ C.α₂ := Real.rpow_nonneg dist_nonneg _
  have he : 0 < e := mul_pos hDτ (by linarith)
  have heNorm : ‖fderiv ℝ F z₀ - ContinuousLinearMap.id ℝ (Coord du ds)‖ ≤ e :=
    hChange₀.trans (mul_le_mul (le_max_left _ _)
      (by linarith) (add_nonneg hdist (norm_nonneg z₀)) hDτ.le)
  have hesmall : e * (1 + A) ≤ 1 / 2 := by
    refine le_trans ?_ hεsmall.le
    have hDistPow : dist p q ^ C.α₂ ≤ ε ^ C.α₂ :=
      Real.rpow_le_rpow dist_nonneg hpq.le C.α₂_pos.le
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add hDistPow hξε.le) hrε.le) hDτ.le) (by linarith)
  obtain ⟨ηq, ξ', hξ', _, hCq, hGraphq⟩ :=
    exists_graph_reparametrization_slope (η := ηp) (a := 0) hF hηp.contDiffAt hξ
      (hηp' 0) he heNorm hesmall
  refine ⟨ξ', hξ', ηq, hCq, ?_⟩
  intro a ha
  obtain ⟨hImg, hSlope⟩ := hGraphq a ha
  constructor
  · obtain ⟨w, hw, hEq⟩ := hImg
    exact ⟨C.chart p w, ⟨w, by simpa [hGraph] using hw, rfl⟩, hEq⟩
  · have hsup : ‖fderiv ℝ ηp 0‖ ≤ ⨆ b, ‖fderiv ℝ ηp b‖ :=
      le_ciSup ⟨A, fun _ ⟨b, hb⟩ => hb ▸ hηp' b⟩ 0
    calc
      _ ≤ ‖fderiv ℝ ηp 0‖ + 4 * e * (1 + A)^2 := hSlope
      _ ≤ (⨆ b, ‖fderiv ℝ ηp b‖) + 4 * e * (1 + A)^2 := add_le_add hsup le_rfl
      _ = _ := by
        change (⨆ b, ‖fderiv ℝ ηp b‖) + 4 * (Dτ * (dist p q ^ C.α₂ + ξ + r)) * (1 + A)^2 =
          (⨆ b, ‖fderiv ℝ ηp b‖) + (4 * Dτ * (1 + A)^2) * (dist p q ^ C.α₂ + ξ + r)
        ring

section Riemannian

open Bundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [ChartedSpace H M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M]

include I in
/-- In the Riemannian metric, smoothness on chart overlaps gives the uniform
transition neighborhoods used in the graph transform. -/
theorem uniformSmoothChartTransitions_of_riemannian {T : M ≃ₜ M} {μ : Measure M} {lam δ : ℝ}
    (C : LyapunovCharts T μ lam δ du ds)
    (hSmooth : ∀ p ∈ C.reg, ∀ q ∈ C.reg,
      ContDiffOn ℝ 1 ((C.chart q).symm ∘ C.chart p)
        ((C.chart p).source ∩ (C.chart p) ⁻¹' (C.chart q).target)) :
    UniformSmoothChartTransitions C := by
  intro τ hτ
  let ρ := min τ (τ^2 / (2 * (τ⁻¹ + 1)))
  have hρ : 0 < ρ := lt_min hτ (by positivity)
  have hρτ : ρ ≤ τ := min_le_left _ _
  have hρmul : ρ * (2 * (τ⁻¹ + 1)) ≤ τ^2 :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hρsum : τ⁻¹ * ρ + ρ < τ^2 := by nlinarith only [hρmul, sq_pos_of_pos hτ]
  refine ⟨ρ, hρ, ?_⟩
  intro p hp q hq hpq
  have hqsub : ball (0 : Coord du ds) τ ⊆ ball (0 : Coord du ds) (C.rad q) :=
    ball_subset_ball hq.2
  have hqopen : ball q (τ * τ) ⊆ C.chart q '' ball (0 : Coord du ds) τ := by
    have hopen := Manifold.ball_subset_image_of_le_dist (I := I) (C.chart q) hτ
      (hqsub.trans (C.ball_subset_source q hq.1)) (p := 0) ?_
    · simpa only [C.chart_zero q hq.1] using hopen
    · intro v hv
      have h := C.dist_le_chart q hq.1 v (hqsub hv) 0 (mem_ball_self (C.rad_pos q hq.1))
      have hmul := mul_le_mul_of_nonneg_left h (C.rad_pos q hq.1).le
      rw [← mul_assoc, mul_inv_cancel₀ (C.rad_pos q hq.1).ne', one_mul] at hmul
      exact (mul_le_mul_of_nonneg_right hq.2 dist_nonneg).trans hmul
  have hpsub : ball (0 : Coord du ds) ρ ⊆ ball (0 : Coord du ds) (C.rad p) :=
    ball_subset_ball (hρτ.trans hp.2)
  have hsubset : ball (0 : Coord du ds) ρ ⊆
      (C.chart p).source ∩ (C.chart p) ⁻¹' (C.chart q).target := by
    intro v hv
    refine ⟨C.ball_subset_source p hp.1 (hpsub hv), ?_⟩
    have hdist := C.dist_chart_le p hp.1 v (hpsub hv) 0 (mem_ball_self (C.rad_pos p hp.1))
    rw [C.chart_zero p hp.1] at hdist
    have hInv := inv_anti₀ hτ hp.2
    have hnear : dist (C.chart p v) q < τ * τ := by
      calc
        _ ≤ dist (C.chart p v) p + dist p q := dist_triangle _ _ _
        _ ≤ (C.rad p)⁻¹ * dist v 0 + dist p q := add_le_add hdist le_rfl
        _ ≤ τ⁻¹ * ρ + ρ := add_le_add
          (mul_le_mul hInv (mem_ball.mp hv).le dist_nonneg (inv_nonneg.mpr hτ.le)) hpq.le
        _ < _ := by simpa only [pow_two] using hρsum
    obtain ⟨w, hw, heq⟩ := hqopen (mem_ball.mpr hnear)
    change C.chart p v ∈ (C.chart q).target
    rw [← heq]
    exact (C.chart q).map_source (C.ball_subset_source q hq.1 (hqsub hw))
  exact ⟨hsubset, (hSmooth p hp.1 q hq.1).mono hsubset⟩

end Riemannian

end RenormalisationCLT.Pesin.Maldonado

namespace RenormalisationCLT.PesinUnstable.Charts

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- Affine changes of manifold charts are `C¹` on their natural overlap. -/
theorem contDiffOn_affineChart_transition (c c' x y : M) (Lx Ly : V ≃L[ℝ] E) :
    ContDiffOn ℝ 1 ((affineChart I c' y Ly).symm ∘ affineChart I c x Lx)
      ((affineChart I c x Lx).source ∩ (affineChart I c x Lx) ⁻¹' (affineChart I c' y Ly).target) := by
  let S := (affineChart I c x Lx).source ∩ (affineChart I c x Lx) ⁻¹' (affineChart I c' y Ly).target
  let g (v : V) := Lx v + extChartAt I c x
  have hG : ContDiff ℝ 1 g :=
    Lx.toContinuousLinearMap.contDiff.add contDiff_const
  have hMaps : Set.MapsTo g S (chartDom I (id : M → M) c c') := by
    intro v hv
    refine ⟨(mem_affineChart_source I).mp hv.1, ?_⟩
    have hDest : affineChart I c x Lx v ∈ (affineChart I c' y Ly).target := hv.2
    rw [affineChart, OpenPartialHomeomorph.trans_target] at hDest
    exact hDest.1
  have hRep := (contDiffOn_chartRep (I := I) (T := (id : M → M)) contMDiff_id c c').comp
    hG.contDiffOn hMaps
  have hs : ContDiffOn ℝ 1
      (fun v => Ly.symm (chartRep I (id : M → M) c c' (g v) - extChartAt I c' y)) S :=
    Ly.symm.toContinuousLinearMap.contDiff.fun_comp_contDiffOn (hRep.sub contDiffOn_const)
  refine hs.congr fun v _ => ?_
  rw [Function.comp_apply, affineChart_symm_apply, affineChart_apply, chartRep_apply]
  rfl

end RenormalisationCLT.PesinUnstable.Charts

namespace RenormalisationCLT.Pesin.Maldonado

open Bundle PesinUnstable.Charts

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [MeasurableSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]
  {T : M ≃ₜ M} {μ : Measure M} {lam δ : ℝ} {du ds : ℕ}

/-- Lyapunov charts constructed by recentring and applying a frame in ordinary
manifold charts satisfy the transition hypothesis of the graph transform. -/
theorem uniformSmoothChartTransitions_of_affine {C : LyapunovCharts T μ lam δ du ds}
    (centre : C.reg → M) (frame : C.reg → Coord du ds ≃L[ℝ] E)
    (hChart : ∀ x : C.reg, C.chart x = affineChart I (centre x) x (frame x)) :
    UniformSmoothChartTransitions C := by
  apply uniformSmoothChartTransitions_of_riemannian (I := I)
  intro p hp q hq
  rw [hChart ⟨p, hp⟩, hChart ⟨q, hq⟩]
  exact contDiffOn_affineChart_transition I _ _ _ _ _ _

end RenormalisationCLT.Pesin.Maldonado
