import RenormalisationCLT.Pesin.Maldonado.ChartIteration
import RenormalisationCLT.Pesin.Maldonado.Proofs.ChartA7
import RenormalisationCLT.Pesin.Maldonado.Proofs.ChartA8

/-! Tracking along transverse graphs during local approximations to unstable holonomy. -/

open Set Metric MeasureTheory
open scoped NNReal

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado

open ChartA

variable {M : Type*} [MetricSpace M] [MeasurableSpace M]
  {T : M ≃ₜ M} {μ : Measure M} {lam δ : ℝ} {du ds : ℕ}
  (C : LyapunovCharts T μ lam δ du ds)

/-- The centre-stable projection of a chart map has the indicated
Lipschitz bound, independently of the unstable expansion. -/
theorem norm_snd_fext_sub_le {x : M} (hx : x ∈ C.reg) (hδ : 0 ≤ δ)
    (p q : Coord du ds) :
    ‖(C.fext x p - C.fext x q).2‖ ≤ (Real.exp δ + δ) * ‖p - q‖ := by
  let P := C.fext x p - C.fext x q
  let L := C.lin x (p - q)
  have hErr : ‖P.2 - L.2‖ ≤ δ * ‖p - q‖ :=
    (norm_snd_le (P - L)).trans (pert_le C hδ hx p q)
  have hLin : ‖L.2‖ ≤ Real.exp δ * ‖p - q‖ := by
    rw [show L.2 = (C.lin x (0, (p - q).2)).2 from lin_snd C _ _]
    exact (C.lin_contract x hx _).trans (mul_le_mul_of_nonneg_left (norm_snd_le _) (Real.exp_pos _).le)
  calc
    _ ≤ ‖P.2 - L.2‖ + ‖L.2‖ := norm_le_norm_sub_add _ _
    _ ≤ δ * ‖p - q‖ + Real.exp δ * ‖p - q‖ := add_le_add hErr hLin
    _ = _ := by ring

/-- Once corresponding orbit points stay on the same slope-one transverse
graphs, their forward separation is bounded by the centre-stable rate. -/
theorem norm_fwd_sub_le_of_vertical_differences {x : M} (hx : x ∈ C.reg) (hδ : 0 ≤ δ)
    (p q : Coord du ds) (n : ℕ)
    (hGraph : ∀ j ≤ n, ‖(C.fwd x j p - C.fwd x j q).1‖ ≤ ‖(C.fwd x j p - C.fwd x j q).2‖) :
    ‖C.fwd x n p - C.fwd x n q‖ ≤ (Real.exp δ + δ) ^ n * ‖p - q‖ := by
  induction n with
  | zero => simp [LyapunovCharts.fwd]
  | succ n ih =>
    have hStep := norm_snd_fext_sub_le C (C.iterate_mem_reg hx n) hδ
      (C.fwd x n p) (C.fwd x n q)
    rw [Prod.norm_def, max_eq_right (hGraph (n + 1) le_rfl)]
    change ‖(C.fext ((⇑T)^[n] x) (C.fwd x n p) - C.fext ((⇑T)^[n] x) (C.fwd x n q)).2‖ ≤ _
    apply hStep.trans
    rw [pow_succ', mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (ih (fun j hj => hGraph j (Nat.le_succ_of_le hj))) (add_nonneg (Real.exp_pos _).le hδ)

/-- The forward estimate applies on any preimage of a transversal for which
the finite inverse graph transforms stay in the slope-one cone. -/
theorem norm_fwd_sub_le_of_pullback_transversal {x : M} (hx : x ∈ C.reg) (hδ : 0 ≤ δ)
    (F : CSGraphFoliation du ds) (n : ℕ) (p q : Coord du ds)
    (hq : q ∈ C.fakeLeaf x n F p)
    (hGraph : ∀ z ∈ C.reg, ∀ k ≤ n, ∀ w, ∃ g : Eu ds → Eu du,
      LipschitzWith 1 g ∧ C.fakeLeaf z k F w = {a | a.1 = g a.2}) :
    ∀ j ≤ n, ‖C.fwd x j p - C.fwd x j q‖ ≤ (Real.exp δ + δ) ^ j * ‖p - q‖ := by
  intro j hj
  apply norm_fwd_sub_le_of_vertical_differences C hx hδ p q j
  intro k hk
  have hkn := hk.trans hj
  obtain ⟨g, hg, he⟩ := hGraph ((⇑T)^[k] x) (C.iterate_mem_reg hx k) (n - k)
    (Nat.sub_le _ _) (C.fwd x k p)
  have hq' : C.fwd x k q ∈ C.fakeLeaf ((⇑T)^[k] x) (n - k) F (C.fwd x k p) := by
    change C.fwd ((⇑T)^[k] x) (n - k) (C.fwd x k q) ∈
      F.leaf (C.fwd ((⇑T)^[k] x) (n - k) (C.fwd x k p))
    rw [← Function.comp_apply (f := C.fwd ((⇑T)^[k] x) (n - k)),
      ← Function.comp_apply (f := C.fwd ((⇑T)^[k] x) (n - k)),
      ← C.fwd_add, Nat.add_sub_of_le hkn]
    exact hq
  have hp' : C.fwd x k p ∈ C.fakeLeaf ((⇑T)^[k] x) (n - k) F (C.fwd x k p) :=
    F.mem_self _
  rw [he] at hp' hq'
  have h := hg.dist_le_mul (C.fwd x k p).2 (C.fwd x k q).2
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm,
    show g (C.fwd x k p).2 = (C.fwd x k p).1 from hp'.symm,
    show g (C.fwd x k q).2 = (C.fwd x k q).1 from hq'.symm] at h
  exact h

/-- A small tube around a tracked centre on a transverse graph is realized
by the manifold iterates throughout the finite return. -/
theorem chart_realization_of_transverse_tube {x : M} (hx : x ∈ C.reg) (hδ : 0 ≤ δ)
    (F : CSGraphFoliation du ds) (n : ℕ) (p q : Coord du ds)
    (hq : q ∈ C.fakeLeaf x n F p)
    (hGraph : ∀ z ∈ C.reg, ∀ k ≤ n, ∀ w, ∃ g : Eu ds → Eu du,
      LipschitzWith 1 g ∧ C.fakeLeaf z k F w = {a | a.1 = g a.2})
    (hCenter : ∀ j ≤ n, ‖C.fwd x j p‖ ≤ C.rad ((⇑T)^[j] x) / 2)
    (hSmall : (Real.exp δ + δ) ^ n * ‖p - q‖ ≤ Real.exp (-δ * n) * C.rad x / 4) :
    ∀ j ≤ n,
      ‖C.fwd x j q‖ ≤ (3 / 4 : ℝ) * C.rad ((⇑T)^[j] x) ∧
      C.chart ((⇑T)^[j] x) (C.fwd x j q) = (⇑T)^[j] (C.chart x q) := by
  have ha : 1 ≤ Real.exp δ + δ := (Real.one_le_exp hδ).trans (le_add_of_nonneg_right hδ)
  have hTube (j : ℕ) (hj : j ≤ n) :
      ‖C.fwd x j q‖ ≤ (3 / 4 : ℝ) * C.rad ((⇑T)^[j] x) := by
    have hExp : Real.exp (-δ * n) ≤ Real.exp (-δ * j) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (Nat.cast_le.mpr hj) (neg_nonpos.mpr hδ))
    have hRad : Real.exp (-δ * n) * C.rad x ≤ C.rad ((⇑T)^[j] x) :=
      (mul_le_mul_of_nonneg_right hExp (C.rad_pos x hx).le).trans (C.rad_iterate_lower hx j)
    have hDist := norm_fwd_sub_le_of_pullback_transversal C hx hδ F n p q hq hGraph j hj
    have hNorm : ‖C.fwd x j p - C.fwd x j q‖ ≤ C.rad ((⇑T)^[j] x) / 4 := by
      calc
        _ ≤ (Real.exp δ + δ) ^ j * ‖p - q‖ := hDist
        _ ≤ (Real.exp δ + δ) ^ n * ‖p - q‖ :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ha hj) (norm_nonneg _)
        _ ≤ Real.exp (-δ * n) * C.rad x / 4 := hSmall
        _ ≤ _ := div_le_div_of_nonneg_right hRad (by norm_num)
    have hTri := norm_le_norm_sub_add (C.fwd x j q) (C.fwd x j p)
    rw [norm_sub_rev] at hTri
    linarith only [hTri, hNorm, hCenter j hj]
  intro j hj
  refine ⟨hTube j hj, C.chart_fwd_eq_iterate_of_mem hx q j (fun k hk => ?_)⟩
  have hr := C.rad_pos _ (C.iterate_mem_reg hx k)
  exact mem_ball_zero_iff.mpr ((hTube k (hk.le.trans hj)).trans_lt (by linarith))

end RenormalisationCLT.Pesin.Maldonado
