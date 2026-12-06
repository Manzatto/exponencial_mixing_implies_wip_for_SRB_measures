import Mathlib

/-!
# Hölder calculus for chart maps

Analytic lemmas used to build uniform charts for a `C^{1+β}` diffeomorphism and Lyapunov charts.
`g` is typically the derivative `a ↦ fderiv ℝ f a` of a chart representative.

* `HolderOn g s C β` : `‖g a - g b‖ ≤ C ‖a - b‖^β` on `s`;
* `LocHolderAt g β a` : `g` is `β`-Hölder on a neighbourhood of `a`;
* closure properties: `LocHolderAt.congr`, `LocHolderAt.of_lipschitzOnWith`,
  `LocHolderAt.of_contDiffAt` (for `β ≤ 1`), `LocHolderAt.comp_lipschitz`,
  `LocHolderAt.clm_comp` (products of operator-valued maps), `LocHolderAt.add`;
* `exists_holderOn_of_isCompact` : **local to uniform** — on a compact set where `g` is
  locally `β`-Hölder and bounded, it is `β`-Hölder with one constant;
* `norm_sub_sub_fderiv_le` : on a ball `closedBall c r`, a map with `β`-Hölder derivative
  differs from its linearisation at `c` by a `C r^β`-Lipschitz map;
* `holderOn_fderiv_conj` / `fderiv_conj` : conjugation by linear maps;
* `fderiv_rescale` / `holderOn_fderiv_rescale` : rescaling `v ↦ s⁻¹ f (s v)` multiplies the
  Hölder constant of the derivative by `s^β`.
-/

open Set Filter Topology Metric
open scoped NNReal

noncomputable section

set_option linter.unusedSectionVars false

namespace RenormalisationCLT.PesinUnstable.Charts

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-! ### Hölder maps on sets and at points -/

/-- `g` is `β`-Hölder on `s` with constant `C`. -/
def HolderOn (g : E → F) (s : Set E) (C β : ℝ) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, ‖g a - g b‖ ≤ C * ‖a - b‖ ^ β

/-- `g` is `β`-Hölder on a neighbourhood of `a`. -/
def LocHolderAt (g : E → F) (β : ℝ) (a : E) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ U ∈ 𝓝 a, HolderOn g U C β

theorem HolderOn.mono {g : E → F} {s t : Set E} {C β : ℝ} (h : HolderOn g s C β) (hts : t ⊆ s) :
    HolderOn g t C β := fun a ha b hb => h a (hts ha) b (hts hb)

theorem HolderOn.mono_const {g : E → F} {s : Set E} {C C' β : ℝ} (h : HolderOn g s C β)
    (hC : C ≤ C') : HolderOn g s C' β := fun a ha b hb =>
  (h a ha b hb).trans (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg (norm_nonneg _) _))

theorem HolderOn.locHolderAt {g : E → F} {s : Set E} {C β : ℝ} (h : HolderOn g s C β)
    (hC : 0 ≤ C) {a : E} (hs : s ∈ 𝓝 a) : LocHolderAt g β a := ⟨C, hC, s, hs, h⟩

theorem LocHolderAt.congr {g g' : E → F} {β : ℝ} {a : E} (h : LocHolderAt g β a)
    (hg : g =ᶠ[𝓝 a] g') : LocHolderAt g' β a := by
  obtain ⟨C, hC, U, hU, hH⟩ := h
  refine ⟨C, hC, U ∩ {x | g x = g' x}, inter_mem hU hg, fun x hx y hy => ?_⟩
  rw [← hx.2, ← hy.2]
  exact hH x hx.1 y hy.1

theorem LocHolderAt.mono_nhds {g : E → F} {β : ℝ} {a : E} (h : LocHolderAt g β a) {V : Set E}
    (hV : V ∈ 𝓝 a) : ∃ C : ℝ, 0 ≤ C ∧ ∃ U ∈ 𝓝 a, U ⊆ V ∧ HolderOn g U C β := by
  obtain ⟨C, hC, U, hU, hH⟩ := h
  exact ⟨C, hC, U ∩ V, inter_mem hU hV, inter_subset_right, hH.mono inter_subset_left⟩

/-- For `‖t‖ ≤ 1` and `β ≤ 1`, `t ≤ t^β`. -/
theorem le_rpow_of_le_one {t β : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hβ : β ≤ 1) :
    t ≤ t ^ β := Real.self_le_rpow_of_le_one ht0 ht1 hβ

theorem LocHolderAt.of_lipschitzOnWith {g : E → F} {K : ℝ≥0} {V : Set E} {a : E}
    (hV : V ∈ 𝓝 a) (hg : LipschitzOnWith K g V) {β : ℝ} (hβ : β ≤ 1) : LocHolderAt g β a := by
  refine ⟨K, K.coe_nonneg, V ∩ ball a (1 / 2), inter_mem hV (ball_mem_nhds _ (by norm_num)),
    fun x hx y hy => ?_⟩
  have hxy : ‖x - y‖ ≤ 1 := by
    have h1 := hx.2; have h2 := hy.2
    rw [mem_ball, dist_eq_norm] at h1 h2
    calc ‖x - y‖ = ‖(x - a) - (y - a)‖ := by congr 1; abel
      _ ≤ ‖x - a‖ + ‖y - a‖ := norm_sub_le _ _
      _ ≤ 1 := by linarith
  rw [← dist_eq_norm, ← dist_eq_norm]
  refine (hg.dist_le_mul x hx.1 y hy.1).trans ?_
  exact mul_le_mul_of_nonneg_left (le_rpow_of_le_one dist_nonneg (by rwa [dist_eq_norm]) hβ)
    K.coe_nonneg

theorem LocHolderAt.of_contDiffAt {g : E → F} {a : E} (hg : ContDiffAt ℝ 1 g a) {β : ℝ}
    (hβ : β ≤ 1) : LocHolderAt g β a := by
  obtain ⟨K, t, ht, hK⟩ := hg.exists_lipschitzOnWith
  exact LocHolderAt.of_lipschitzOnWith ht hK hβ

theorem LocHolderAt.const (c : F) {β : ℝ} (a : E) : LocHolderAt (fun _ : E => c) β a :=
  ⟨0, le_rfl, univ, univ_mem, fun _ _ _ _ => by simp⟩

/-- Composition with a locally Lipschitz map. -/
theorem LocHolderAt.comp_lipschitz {g : F → G} {h : E → F} {a : E} {β : ℝ} (hβ : 0 ≤ β)
    (hg : LocHolderAt g β (h a)) (hc : ContinuousAt h a) {K : ℝ≥0} {V : Set E} (hV : V ∈ 𝓝 a)
    (hh : LipschitzOnWith K h V) : LocHolderAt (g ∘ h) β a := by
  obtain ⟨C, hC, U, hU, hH⟩ := hg
  refine ⟨C * (K : ℝ) ^ β, mul_nonneg hC (Real.rpow_nonneg K.coe_nonneg _),
    V ∩ h ⁻¹' U, inter_mem hV (hc hU), fun x hx y hy => ?_⟩
  refine (hH _ hx.2 _ hy.2).trans ?_
  have h1 : ‖h x - h y‖ ≤ K * ‖x - y‖ := by
    rw [← dist_eq_norm, ← dist_eq_norm]; exact hh.dist_le_mul x hx.1 y hy.1
  calc C * ‖h x - h y‖ ^ β ≤ C * ((K : ℝ) * ‖x - y‖) ^ β :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) h1 hβ) hC
    _ = C * (K : ℝ) ^ β * ‖x - y‖ ^ β := by
        rw [Real.mul_rpow K.coe_nonneg (norm_nonneg _)]; ring

/-- A locally Hölder map is locally bounded. -/
theorem LocHolderAt.exists_bound {g : E → F} {β : ℝ} {a : E} (hβ : 0 ≤ β)
    (h : LocHolderAt g β a) : ∃ B : ℝ, 0 ≤ B ∧ ∃ U ∈ 𝓝 a, ∀ x ∈ U, ‖g x‖ ≤ B := by
  obtain ⟨C, hC, U, hU, hH⟩ := h
  refine ⟨‖g a‖ + C, by positivity, U ∩ closedBall a 1,
    inter_mem hU (closedBall_mem_nhds _ one_pos), fun x hx => ?_⟩
  have hxa : ‖x - a‖ ≤ 1 := by simpa [dist_eq_norm] using hx.2
  have h1 : ‖x - a‖ ^ β ≤ 1 := Real.rpow_le_one (norm_nonneg _) hxa hβ
  have h2 := hH x hx.1 a (mem_of_mem_nhds hU)
  calc ‖g x‖ = ‖g a + (g x - g a)‖ := by congr 1; abel
    _ ≤ ‖g a‖ + ‖g x - g a‖ := norm_add_le _ _
    _ ≤ ‖g a‖ + C * 1 := by gcongr; exact h2.trans (mul_le_mul_of_nonneg_left h1 hC)
    _ = ‖g a‖ + C := by ring

theorem LocHolderAt.add {g₁ g₂ : E → F} {β : ℝ} {a : E} (h₁ : LocHolderAt g₁ β a)
    (h₂ : LocHolderAt g₂ β a) : LocHolderAt (fun x => g₁ x + g₂ x) β a := by
  obtain ⟨C₁, hC₁, U₁, hU₁, hH₁⟩ := h₁
  obtain ⟨C₂, hC₂, U₂, hU₂, hH₂⟩ := h₂
  refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, U₁ ∩ U₂, inter_mem hU₁ hU₂, fun x hx y hy => ?_⟩
  calc ‖g₁ x + g₂ x - (g₁ y + g₂ y)‖ = ‖(g₁ x - g₁ y) + (g₂ x - g₂ y)‖ := by congr 1; abel
    _ ≤ ‖g₁ x - g₁ y‖ + ‖g₂ x - g₂ y‖ := norm_add_le _ _
    _ ≤ C₁ * ‖x - y‖ ^ β + C₂ * ‖x - y‖ ^ β := add_le_add (hH₁ x hx.1 y hy.1) (hH₂ x hx.2 y hy.2)
    _ = (C₁ + C₂) * ‖x - y‖ ^ β := by ring

theorem LocHolderAt.clm_apply {g : E → F} {β : ℝ} {a : E} (L : F →L[ℝ] G)
    (h : LocHolderAt g β a) : LocHolderAt (fun x => L (g x)) β a := by
  obtain ⟨C, hC, U, hU, hH⟩ := h
  refine ⟨‖L‖ * C, mul_nonneg (norm_nonneg _) hC, U, hU, fun x hx y hy => ?_⟩
  rw [← map_sub]
  refine (L.le_opNorm _).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hH x hx y hy) (norm_nonneg _)

/-- Products (compositions) of locally Hölder operator-valued maps are locally Hölder. -/
theorem LocHolderAt.clm_comp {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    {g₁ : E → F →L[ℝ] G} {g₂ : E → F' →L[ℝ] F} {β : ℝ} {a : E} (hβ : 0 ≤ β)
    (h₁ : LocHolderAt g₁ β a) (h₂ : LocHolderAt g₂ β a) :
    LocHolderAt (fun x => (g₁ x).comp (g₂ x)) β a := by
  obtain ⟨B₁, hB₁, V₁, hV₁, hb₁⟩ := h₁.exists_bound hβ
  obtain ⟨B₂, hB₂, V₂, hV₂, hb₂⟩ := h₂.exists_bound hβ
  obtain ⟨C₁, hC₁, U₁, hU₁, hH₁⟩ := h₁
  obtain ⟨C₂, hC₂, U₂, hU₂, hH₂⟩ := h₂
  refine ⟨C₁ * B₂ + B₁ * C₂, by positivity, (U₁ ∩ V₁) ∩ (U₂ ∩ V₂),
    inter_mem (inter_mem hU₁ hV₁) (inter_mem hU₂ hV₂), fun x hx y hy => ?_⟩
  have e : (g₁ x).comp (g₂ x) - (g₁ y).comp (g₂ y) =
      (g₁ x - g₁ y).comp (g₂ x) + (g₁ y).comp (g₂ x - g₂ y) := by
    ext v; simp
  rw [e]
  have hp := Real.rpow_nonneg (norm_nonneg (x - y)) β
  calc ‖(g₁ x - g₁ y).comp (g₂ x) + (g₁ y).comp (g₂ x - g₂ y)‖
      ≤ ‖g₁ x - g₁ y‖ * ‖g₂ x‖ + ‖g₁ y‖ * ‖g₂ x - g₂ y‖ :=
        (norm_add_le _ _).trans (add_le_add (ContinuousLinearMap.opNorm_comp_le _ _)
          (ContinuousLinearMap.opNorm_comp_le _ _))
    _ ≤ (C₁ * ‖x - y‖ ^ β) * B₂ + B₁ * (C₂ * ‖x - y‖ ^ β) := by
        gcongr
        · exact hH₁ x hx.1.1 y hy.1.1
        · exact hb₂ x hx.2.2
        · exact hb₁ y hy.1.2
        · exact hH₂ x hx.2.1 y hy.2.1
    _ = (C₁ * B₂ + B₁ * C₂) * ‖x - y‖ ^ β := by ring

/-! ### Local to uniform -/

/-- **Local to uniform Hölder bound on a compact set.** -/
theorem exists_holderOn_of_isCompact {g : E → F} {s : Set E} {β : ℝ} (hβ : 0 < β)
    (hs : IsCompact s) (hloc : ∀ a ∈ s, LocHolderAt g β a) {B : ℝ}
    (hB : ∀ x ∈ s, ‖g x‖ ≤ B) : ∃ C : ℝ, 0 ≤ C ∧ HolderOn g s C β := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨0, le_rfl, fun a ha => absurd ha (by simp)⟩
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB x₀ hx₀)
  choose! C hC U hU hH using hloc
  have hopen : ∀ a ∈ s, interior (U a) ∈ 𝓝 a := fun a ha => interior_mem_nhds.2 (hU a ha)
  obtain ⟨t, hts, hcov⟩ := hs.elim_nhds_subcover (fun a => interior (U a)) hopen
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric (c := fun i : t => interior (U i)) hs
    (fun _ => isOpen_interior) (by
      intro x hx
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (hcov hx)
      exact mem_iUnion.2 ⟨⟨i, hi⟩, hxi⟩)
  set Cmax : ℝ := ∑ i ∈ t, C i
  have hCi : ∀ i ∈ t, C i ≤ Cmax := fun i hi =>
    Finset.single_le_sum (f := C) (fun j hj => hC j (hts j hj)) hi
  have hCmax : 0 ≤ Cmax := Finset.sum_nonneg fun j hj => hC j (hts j hj)
  set C' : ℝ := 2 * B * δ ^ (-β)
  have hC' : 0 ≤ C' := by positivity
  refine ⟨max Cmax C', le_max_of_le_left hCmax, fun a ha b hb => ?_⟩
  have hp := Real.rpow_nonneg (norm_nonneg (a - b)) β
  rcases lt_or_ge ‖a - b‖ δ with hab | hab
  · obtain ⟨⟨i, hi⟩, hball⟩ := hleb a ha
    have haU : a ∈ U i := interior_subset (hball (mem_ball_self hδ))
    have hbU : b ∈ U i := interior_subset (hball (by rw [mem_ball, dist_comm, dist_eq_norm]; exact hab))
    refine (hH i (hts i hi) a haU b hbU).trans ?_
    exact mul_le_mul_of_nonneg_right ((hCi i hi).trans (le_max_left _ _)) hp
  · have h2B : ‖g a - g b‖ ≤ 2 * B := by
      calc ‖g a - g b‖ ≤ ‖g a‖ + ‖g b‖ := norm_sub_le _ _
        _ ≤ B + B := add_le_add (hB a ha) (hB b hb)
        _ = 2 * B := by ring
    have hδβ : δ ^ (-β) * δ ^ β = 1 := by
      rw [← Real.rpow_add hδ]; simp
    calc ‖g a - g b‖ ≤ 2 * B := h2B
      _ = C' * δ ^ β := by simp only [C']; rw [mul_assoc, hδβ, mul_one]
      _ ≤ C' * ‖a - b‖ ^ β :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hδ.le hab hβ.le) hC'
      _ ≤ max Cmax C' * ‖a - b‖ ^ β := mul_le_mul_of_nonneg_right (le_max_right _ _) hp

/-! ### Linearisation error on a ball -/

/-- On a convex set `s ∋ c` where the derivative is `β`-Hölder with constant `C` and
`‖x - c‖ ≤ r`, the map `f - D_c f` is `C r^β`-Lipschitz. -/
theorem norm_sub_sub_fderiv_le {f : E → F} {s : Set E} {c : E} {r C β : ℝ} (hβ : 0 ≤ β)
    (hC : 0 ≤ C) (hs : Convex ℝ s) (hcs : c ∈ s) (hsr : s ⊆ closedBall c r)
    (hf : ∀ x ∈ s, DifferentiableAt ℝ f x) (hH : HolderOn (fderiv ℝ f) s C β) {a b : E}
    (ha : a ∈ s) (hb : b ∈ s) :
    ‖(f a - fderiv ℝ f c a) - (f b - fderiv ℝ f c b)‖ ≤ C * r ^ β * ‖a - b‖ := by
  set g : E → F := fun x => f x - fderiv ℝ f c x
  have hg : ∀ x ∈ s, DifferentiableAt ℝ g x := fun x hx =>
    (hf x hx).sub (fderiv ℝ f c).differentiableAt
  have hdg : ∀ x ∈ s, fderiv ℝ g x = fderiv ℝ f x - fderiv ℝ f c := fun x hx => by
    simp only [g]
    exact ((hf x hx).hasFDerivAt.sub (fderiv ℝ f c).hasFDerivAt).fderiv
  have bound : ∀ x ∈ s, ‖fderiv ℝ g x‖ ≤ C * r ^ β := fun x hx => by
    rw [hdg x hx]
    refine (hH x hx c hcs).trans (mul_le_mul_of_nonneg_left ?_ hC)
    have hxr : ‖x - c‖ ≤ r := by simpa [dist_eq_norm] using hsr hx
    exact Real.rpow_le_rpow (norm_nonneg _) hxr hβ
  exact hs.norm_image_sub_le_of_norm_fderiv_le hg bound hb ha

/-! ### Conjugation and rescaling -/

variable {E' F' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F']
  [NormedSpace ℝ F']

/-- Derivative of a linear conjugate `L₂ ∘ f ∘ L₁`. -/
theorem fderiv_conj {f : E → F} (L₁ : E' →L[ℝ] E) (L₂ : F →L[ℝ] F') {v : E'}
    (hf : DifferentiableAt ℝ f (L₁ v)) :
    fderiv ℝ (fun w => L₂ (f (L₁ w))) v = L₂.comp ((fderiv ℝ f (L₁ v)).comp L₁) := by
  have h := (L₂.hasFDerivAt.comp v (hf.hasFDerivAt.comp v L₁.hasFDerivAt))
  exact h.fderiv

theorem differentiableAt_conj {f : E → F} (L₁ : E' →L[ℝ] E) (L₂ : F →L[ℝ] F') {v : E'}
    (hf : DifferentiableAt ℝ f (L₁ v)) : DifferentiableAt ℝ (fun w => L₂ (f (L₁ w))) v :=
  L₂.differentiableAt.comp v (hf.comp v L₁.differentiableAt)

/-- Hölder constant of the derivative of a linear conjugate. -/
theorem holderOn_fderiv_conj {f : E → F} (L₁ : E' →L[ℝ] E) (L₂ : F →L[ℝ] F') {s : Set E'}
    {t : Set E} {C β : ℝ} (hβ : 0 ≤ β) (hC : 0 ≤ C) (hst : ∀ v ∈ s, L₁ v ∈ t)
    (hf : ∀ v ∈ s, DifferentiableAt ℝ f (L₁ v)) (hH : HolderOn (fderiv ℝ f) t C β) :
    HolderOn (fderiv ℝ (fun w => L₂ (f (L₁ w)))) s (‖L₂‖ * C * ‖L₁‖ ^ β * ‖L₁‖) β := by
  intro a ha b hb
  rw [fderiv_conj L₁ L₂ (hf a ha), fderiv_conj L₁ L₂ (hf b hb)]
  have e : L₂.comp ((fderiv ℝ f (L₁ a)).comp L₁) - L₂.comp ((fderiv ℝ f (L₁ b)).comp L₁) =
      L₂.comp ((fderiv ℝ f (L₁ a) - fderiv ℝ f (L₁ b)).comp L₁) := by
    ext v; simp
  rw [e]
  have h1 : ‖L₁ a - L₁ b‖ ≤ ‖L₁‖ * ‖a - b‖ := by rw [← map_sub]; exact L₁.le_opNorm _
  have h2 := hH _ (hst a ha) _ (hst b hb)
  calc ‖L₂.comp ((fderiv ℝ f (L₁ a) - fderiv ℝ f (L₁ b)).comp L₁)‖
      ≤ ‖L₂‖ * (‖fderiv ℝ f (L₁ a) - fderiv ℝ f (L₁ b)‖ * ‖L₁‖) :=
        (L₂.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left
          (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ ‖L₂‖ * ((C * (‖L₁‖ * ‖a - b‖) ^ β) * ‖L₁‖) := by
        gcongr
        exact h2.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (norm_nonneg _) h1 hβ) hC)
    _ = ‖L₂‖ * C * ‖L₁‖ ^ β * ‖L₁‖ * ‖a - b‖ ^ β := by
        rw [Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]; ring

/-- The rescaled map `v ↦ s⁻¹ f (s v)`. -/
def rescale (f : E → F) (s : ℝ) : E → F := fun v => s⁻¹ • f (s • v)

theorem rescale_eq_conj (f : E → F) (s : ℝ) :
    rescale f s = fun v => (s⁻¹ • ContinuousLinearMap.id ℝ F) (f ((s • ContinuousLinearMap.id ℝ E) v)) := by
  funext v; simp [rescale]

theorem rescale_zero_of {f : E → F} {s : ℝ} (hf : f 0 = 0) : rescale f s 0 = 0 := by
  simp [rescale, hf]

theorem fderiv_rescale {f : E → F} {s : ℝ} (hs : s ≠ 0) {v : E}
    (hf : DifferentiableAt ℝ f (s • v)) : fderiv ℝ (rescale f s) v = fderiv ℝ f (s • v) := by
  rw [rescale_eq_conj, fderiv_conj _ _ (by simpa using hf)]
  ext w
  simp [smul_smul, mul_inv_cancel₀ hs]

theorem differentiableAt_rescale {f : E → F} {s : ℝ} {v : E}
    (hf : DifferentiableAt ℝ f (s • v)) : DifferentiableAt ℝ (rescale f s) v := by
  rw [rescale_eq_conj]; exact differentiableAt_conj _ _ (by simpa using hf)

/-- **Rescaling** multiplies the Hölder constant of the derivative by `s^β`. -/
theorem holderOn_fderiv_rescale {f : E → F} {s : ℝ} (hs : 0 < s) {t : Set E} {C β : ℝ}
    (hf : ∀ v ∈ t, DifferentiableAt ℝ f v)
    (hH : HolderOn (fderiv ℝ f) t C β) :
    HolderOn (fderiv ℝ (rescale f s)) ((s • ·) ⁻¹' t) (C * s ^ β) β := by
  intro a ha b hb
  rw [fderiv_rescale hs.ne' (hf _ ha), fderiv_rescale hs.ne' (hf _ hb)]
  refine (hH _ ha _ hb).trans (le_of_eq ?_)
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg hs.le,
    Real.mul_rpow hs.le (norm_nonneg _)]
  ring

/-- Rescaling preserves the derivative at `0`. -/
theorem fderiv_rescale_zero {f : E → F} {s : ℝ} (hs : s ≠ 0) (hf : DifferentiableAt ℝ f 0) :
    fderiv ℝ (rescale f s) 0 = fderiv ℝ f 0 := by
  rw [fderiv_rescale hs (by simpa using hf), smul_zero]

end RenormalisationCLT.PesinUnstable.Charts
