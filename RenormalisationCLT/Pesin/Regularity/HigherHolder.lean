import RenormalisationCLT.Pesin.Unstable.ChartsHolder
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-! Local two-point Hölder estimates for higher derivatives. -/

open Set Filter Function
open scoped ContDiff Topology

namespace RenormalisationCLT.PesinUnstable.Charts

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {α : ℝ} {a : E}

theorem LocHolderAt.comp_outer_contDiffAt {f : E → F} {g : F → G}
    (hf : LocHolderAt f α a) (hc : ContinuousAt f a) (hg : ContDiffAt ℝ 1 g (f a)) :
    LocHolderAt (g ∘ f) α a := by
  obtain ⟨C, hC, V, hV, hHolder⟩ := hf
  obtain ⟨L, U, hU, hLip⟩ := hg.exists_lipschitzOnWith
  refine ⟨(L : ℝ) * C, mul_nonneg L.coe_nonneg hC, V ∩ f ⁻¹' U,
    inter_mem hV (hc.preimage_mem_nhds hU), fun x hx y hy => ?_⟩
  change ‖g (f x) - g (f y)‖ ≤ _
  rw [← dist_eq_norm, mul_assoc]
  exact (hLip.dist_le_mul _ hx.2 _ hy.2).trans
    (mul_le_mul_of_nonneg_left (by rw [dist_eq_norm]; exact hHolder x hx.1 y hy.1) L.coe_nonneg)

theorem LocHolderAt.pi_finite {ι : Type*} [Fintype ι] {Y : ι → Type*}
    [∀ i, NormedAddCommGroup (Y i)] [∀ i, NormedSpace ℝ (Y i)]
    {f : ∀ i, E → Y i} (h : ∀ i, LocHolderAt (f i) α a) :
    LocHolderAt (fun x i => f i x) α a := by
  classical
  choose C hC V hV hHolder using h
  let B := ∑ i, C i
  have hB : 0 ≤ B := Finset.sum_nonneg fun i _ => hC i
  refine ⟨B, hB, ⋂ i, V i, iInter_mem.mpr hV, fun x hx y hy => ?_⟩
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hB (Real.rpow_nonneg (norm_nonneg _) _))).mpr
  intro i
  exact (hHolder i x (mem_iInter.mp hx i) y (mem_iInter.mp hy i)).trans
    (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun j _ => hC j) (Finset.mem_univ i))
      (Real.rpow_nonneg (norm_nonneg _) _))

/-- Applying a varying continuous multilinear map to varying arguments
preserves their local Hölder exponent. -/
theorem LocHolderAt.cml_apply {ι : Type*} [Fintype ι] {Y : ι → Type*}
    [∀ i, NormedAddCommGroup (Y i)] [∀ i, NormedSpace ℝ (Y i)]
    {g : E → ContinuousMultilinearMap ℝ Y G} {f : E → ∀ i, Y i}
    (hα : 0 ≤ α) (hg : LocHolderAt g α a) (hf : LocHolderAt f α a) :
    LocHolderAt (fun x => g x (f x)) α a := by
  obtain ⟨B, hB, U, hU, hUg⟩ := hg.exists_bound hα
  obtain ⟨R, hR, V, hV, hVf⟩ := hf.exists_bound hα
  obtain ⟨Cg, hCg, Ug, hUg', hG⟩ := hg
  obtain ⟨Cf, hCf, Vf, hVf', hF⟩ := hf
  let p := Fintype.card ι
  refine ⟨Cg * R ^ p + B * p * R ^ (p - 1) * Cf, by positivity, (U ∩ V) ∩ (Ug ∩ Vf),
    inter_mem (inter_mem hU hV) (inter_mem hUg' hVf'), fun x hx y hy => ?_⟩
  have he : g x (f x) - g y (f y) = (g x - g y) (f x) + (g y (f x) - g y (f y)) := by
    simp only [sub_apply]
    abel
  rw [he]
  calc
    _ ≤ ‖(g x - g y) (f x)‖ + ‖g y (f x) - g y (f y)‖ := norm_add_le _ _
    _ ≤ ‖g x - g y‖ * R ^ p + ‖g y‖ * p * max ‖f x‖ ‖f y‖ ^ (p - 1) * ‖f x - f y‖ :=
      add_le_add ((g x - g y).le_opNorm_mul_pow_card_of_le (hVf x hx.1.2))
        ((g y).norm_image_sub_le (f x) (f y))
    _ ≤ (Cg * ‖x - y‖ ^ α) * R ^ p + B * p * R ^ (p - 1) * (Cf * ‖x - y‖ ^ α) := by
      gcongr
      · exact hG x hx.2.1 y hy.2.1
      · exact hUg y hy.1.1
      · exact max_le (hVf x hx.1.2) (hVf y hy.1.2)
      · exact hF x hx.2.2 y hy.2.2
    _ = _ := by ring

/-- Pairwise local (C^{k,α}) regularity on a normed vector space. -/
structure ContDiffLocHolderAt (k : ℕ) (α : ℝ) (f : E → F) (x : E) : Prop where
  contDiffAt : ContDiffAt ℝ k f x
  holder : LocHolderAt (iteratedFDeriv ℝ k f) α x

namespace ContDiffLocHolderAt

variable {f : E → F} {k : ℕ}

theorem from_contDiffAt_succ (hα : α ≤ 1) (h : ContDiffAt ℝ (k + 1 : ℕ) f a) :
    ContDiffLocHolderAt k α f a := by
  have h₁ : (1 : ℕ∞ω) + k ≤ (↑(k + 1 : ℕ) : ℕ∞ω) := by exact_mod_cast (Nat.add_comm 1 k).le
  exact ⟨h.of_le (by exact_mod_cast Nat.le_succ k),
    LocHolderAt.of_contDiffAt (h.iteratedFDeriv_right h₁) hα⟩

theorem holder_of_order_le (h : ContDiffLocHolderAt k α f a) (hα : α ≤ 1)
    {j : ℕ} (hj : j ≤ k) : LocHolderAt (iteratedFDeriv ℝ j f) α a := by
  rcases hj.eq_or_lt with rfl | hj
  · exact h.holder
  · have h₁ : (1 : ℕ∞ω) + j ≤ k := by exact_mod_cast (show 1 + j ≤ k by omega)
    exact LocHolderAt.of_contDiffAt (h.contDiffAt.iteratedFDeriv_right h₁) hα

theorem holder_zero_iff :
    LocHolderAt (iteratedFDeriv ℝ 0 f) α a ↔ LocHolderAt f α a := by
  have hnorm (x y : E) : ‖iteratedFDeriv ℝ 0 f x - iteratedFDeriv ℝ 0 f y‖ = ‖f x - f y‖ := by
    simp only [iteratedFDeriv_zero_eq_comp, comp_apply, ← map_sub, LinearIsometryEquiv.norm_map]
  simp only [LocHolderAt, HolderOn, hnorm]

theorem congr_of_eventuallyEq {g : E → F} (hf : ContDiffLocHolderAt k α f a)
    (he : g =ᶠ[𝓝 a] f) : ContDiffLocHolderAt k α g a :=
  ⟨hf.contDiffAt.congr_of_eventuallyEq he, hf.holder.congr (he.symm.iteratedFDeriv ℝ k)⟩

theorem add {g : E → F} (hf : ContDiffLocHolderAt k α f a)
    (hg : ContDiffLocHolderAt k α g a) : ContDiffLocHolderAt k α (f + g) a := by
  refine ⟨hf.contDiffAt.add hg.contDiffAt, (hf.holder.add hg.holder).congr ?_⟩
  filter_upwards [hf.contDiffAt.eventually (by simp), hg.contDiffAt.eventually (by simp)] with _ hx hy
  exact (iteratedFDeriv_add_apply hx hy).symm

theorem prodMk {g : E → G} (hf : ContDiffLocHolderAt k α f a)
    (hg : ContDiffLocHolderAt k α g a) :
    ContDiffLocHolderAt k α (fun x => (f x, g x)) a := by
  obtain ⟨C, hC, U, hU, hF⟩ := hf.holder
  obtain ⟨B, hB, V, hV, hG⟩ := hg.holder
  have hSmooth : ∀ᶠ x in 𝓝 a, ContDiffAt ℝ k f x ∧ ContDiffAt ℝ k g x :=
    (hf.contDiffAt.eventually (by simp)).and (hg.contDiffAt.eventually (by simp))
  let Q (x : E) := (iteratedFDeriv ℝ k f x).prod (iteratedFDeriv ℝ k g x)
  refine ⟨hf.contDiffAt.prodMk hg.contDiffAt,
    (show LocHolderAt Q α a from ?_).congr ?_⟩
  · refine ⟨max C B, hC.trans (le_max_left _ _), U ∩ V, inter_mem hU hV, fun x hx y hy => ?_⟩
    have he : Q x - Q y = (iteratedFDeriv ℝ k f x - iteratedFDeriv ℝ k f y).prod
        (iteratedFDeriv ℝ k g x - iteratedFDeriv ℝ k g y) := by ext p <;> rfl
    rw [he, ContinuousMultilinearMap.opNorm_prod, max_le_iff]
    exact ⟨(hF x hx.1 y hy.1).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg (norm_nonneg _) _)),
      (hG x hx.2 y hy.2).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (Real.rpow_nonneg (norm_nonneg _) _))⟩
  · exact hSmooth.mono (fun x hx => (iteratedFDeriv_prodMk hx.1 hx.2 le_rfl).symm)

/-- Composition preserves local Hölder regularity of the last derivative.
At order zero, one of the factors must also be locally Lipschitz. -/
theorem comp {g : F → G} (hα : α ∈ Icc (0 : ℝ) 1) (hg : ContDiffLocHolderAt k α g (f a))
    (hf : ContDiffLocHolderAt k α f a)
    (hDiff : ContDiffAt ℝ 1 g (f a) ∨ ContDiffAt ℝ 1 f a) :
    ContDiffLocHolderAt k α (g ∘ f) a := by
  classical
  refine ⟨hg.contDiffAt.comp a hf.contDiffAt, ?_⟩
  rcases k with _ | k
  · apply holder_zero_iff.mpr
    rcases hDiff with h | h
    · exact (holder_zero_iff.mp hf.holder).comp_outer_contDiffAt hf.contDiffAt.continuousAt h
    · obtain ⟨L, V, hV, hLip⟩ := h.exists_lipschitzOnWith
      exact (holder_zero_iff.mp hg.holder).comp_lipschitz hα.1 hf.contDiffAt.continuousAt hV hLip
  · let m := k + 1
    have hf₁ : ContDiffAt ℝ 1 f a := hf.contDiffAt.of_le (by exact_mod_cast Nat.succ_pos k)
    obtain ⟨L, V, hV, hLip⟩ := hf₁.exists_lipschitzOnWith
    have hEach (c : OrderedFinpartition m) :
        LocHolderAt (fun x => (ftaylorSeries ℝ g (f x)).compAlongOrderedFinpartition
          (ftaylorSeries ℝ f x) c) α a := by
      let P (x : E) (i : Fin c.length) := iteratedFDeriv ℝ (c.partSize i) f x
      let Q := iteratedFDeriv ℝ c.length g ∘ f
      have hP : LocHolderAt P α a :=
        LocHolderAt.pi_finite (fun i => hf.holder_of_order_le hα.2 (c.partSize_le i))
      have hQ : LocHolderAt Q α a :=
        (hg.holder_of_order_le hα.2 c.length_le).comp_lipschitz hα.1
          hf.contDiffAt.continuousAt hV hLip
      exact LocHolderAt.cml_apply hα.1
        (hQ.clm_apply (c.compAlongOrderedFinpartitionL ℝ E F G)) hP
    have hSum (s : Finset (OrderedFinpartition m)) :
        LocHolderAt (fun x => ∑ c ∈ s, (ftaylorSeries ℝ g (f x)).compAlongOrderedFinpartition
          (ftaylorSeries ℝ f x) c) α a := by
      classical
      induction s using Finset.induction_on with
      | empty => simpa only [Finset.sum_empty] using LocHolderAt.const (0 : E [×m]→L[ℝ] G) a
      | insert c s hc hS =>
        simpa only [Finset.sum_insert hc] using (hEach c).add hS
    apply (hSum Finset.univ).congr
    filter_upwards [hf.contDiffAt.eventually (by simp),
      hf.contDiffAt.continuousAt.eventually (hg.contDiffAt.eventually (by simp))] with x hx hy
    exact (iteratedFDeriv_comp hy hx le_rfl).symm

end ContDiffLocHolderAt

end RenormalisationCLT.PesinUnstable.Charts
