import ZilberPink.DirichletCollarLipschitz
import ZilberPink.DirichletExhaustDensity

/-!
# Uniform bounds for the energy density across a shrinking collar
-/

namespace ZilberPink.Energy.Dirichlet.Collar

open Filter Matrix Hermitian Set Metric
open scoped Topology ComplexOrder Matrix.Norms.Frobenius
noncomputable section

variable {r : ℕ} {H K : ℂ → Mat r} {z : ℂ}

private theorem continuous_traceSq :
    Continuous (fun p : Mat r × Mat r => (p.1 * p.2 * p.1 * p.2ᴴ).trace.re) := by
  fun_prop

private theorem continuous_sq {X : Type} [TopologicalSpace X] {A B : X → Mat r} {p : X}
    (hA : ContinuousAt A p) (hB : ContinuousAt B p) (h : (A p).PosDef) :
    ContinuousAt (fun x => cartanSq (A x) (B x)) p := by
  have hi : ContinuousAt Inv.inv (A p) := by
    apply continuousAt_matrix_inv
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ (unitdet h).ne_zero
  have hh : ContinuousAt (fun x => (A x)⁻¹) p := hi.comp hA
  have hg := hh.prodMk hB
  have hf := (continuous_traceSq (r := r)).continuousAt.comp hg
  exact hf

theorem bound_sq (hh : ContinuousAt H z) (hk : ContinuousAt K z)
    (h : (H z).PosDef) (k : (K z).PosDef) (R : ℝ) :
    ∃ B : ℝ, ∀ᶠ y in 𝓝 z, ∀ a ∈ Icc (0:ℝ) 1, ∀ A : Mat r, ‖A‖ ≤ R →
      cartanSq (blend a (H y) (K y)) A ≤ B := by
  let f (p : ℂ × (ℝ × Mat r)) := cartanSq (blend p.2.1 (H p.1) (K p.1)) p.2.2
  let S := Icc (0:ℝ) 1 ×ˢ closedBall (0 : Mat r) R
  have hc : IsCompact S := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hf (p : ℝ × Mat r) (hp : p ∈ S) : ContinuousAt f (z,p) := by
    have ha : ContinuousAt (fun u : ℂ × (ℝ × Mat r) => u.2.1) (z,p) := continuousAt_snd.fst
    have ht : ContinuousAt (fun u : ℂ × (ℝ × Mat r) => blend u.2.1 (H u.1) (K u.1)) (z,p) :=
      (ha.smul (hh.comp continuousAt_fst)).add ((continuousAt_const.sub ha).smul (hk.comp continuousAt_fst))
    exact continuous_sq ht continuousAt_snd.snd (blend_pos h k hp.1)
  have hfg : ContinuousOn (fun p => f (z,p)) S := fun p hp =>
    ((hf p hp).comp (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  obtain ⟨B,hB⟩ := hc.bddAbove_image hfg
  have ht : ∀ᶠ y in 𝓝 z, ∀ p ∈ S, f (y,p) ≤ B + 1 := by
    apply hc.eventually_forall_of_forall_eventually
    intro p hp
    have he := (hB (mem_image_of_mem _ hp)).trans_lt (lt_add_one B)
    exact ((hf p hp).tendsto.eventually (eventually_lt_nhds he)).mono fun _ hh => hh.le
  exact ⟨_,ht.mono fun _ hy a ha A hA => hy (a,A) ⟨ha,mem_closedBall_zero_iff.mpr hA⟩⟩

private theorem norm_vel (H K V W : Mat r) {a : ℝ} (ha : a ∈ Icc 0 1) (e : ℝ) :
    ‖blendVel a e H K V W‖ ≤ ‖V‖ + ‖W‖ + ‖e‖ * ‖H-K‖ := by
  calc
    _ ≤ (‖a • V‖ + ‖(1-a) • W‖) + ‖e • (H-K)‖ :=
      (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ ≤ _ := by
      rw [norm_smul,norm_smul,norm_smul,Real.norm_of_nonneg ha.1,Real.norm_of_nonneg (sub_nonneg.mpr ha.2)]
      exact add_le_add_left (add_le_add (mul_le_of_le_one_left (norm_nonneg _) ha.2)
        (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ ha.1))) _

theorem bound_density {D : Set ℂ} (hc : IsCompact D)
    (hh : ContDiffAt ℝ 1 H z) (hk : ContDiffAt ℝ 1 K z)
    (h : (H z).PosDef) (k : (K z).PosDef)
    (he : ∀ᶠ y in 𝓝 z, y ∈ frontier D → H y = K y) :
    ∃ B : ℝ, ∀ᶠ y in 𝓝 z, y ∈ D → ∀ (δ : ℝ) (hδ : 0 < δ),
      Hermitian.density (blendField (cutoff D hδ) H K) y ≤ B := by
  obtain ⟨C,hC,hg⟩ := decay hc (hh.sub hk) (he.mono fun _ h hf => sub_eq_zero.mpr (h hf))
  let q' (v : ℂ) (y : ℂ) := ‖fderiv ℝ H y v‖ + ‖fderiv ℝ K y v‖
  have hq' (v : ℂ) : ContinuousAt (q' v) z :=
    ((hh.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const).norm.add
      ((hk.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const).norm
  let q := fun y => max (q' 1 y) (q' Complex.I y)
  have hq : ContinuousAt q z := (hq' 1).max (hq' Complex.I)
  obtain ⟨B,hB⟩ := bound_sq hh.continuousAt hk.continuousAt h k (q z + 1 + 4*C)
  refine ⟨B+B,?_⟩
  filter_upwards [hh.eventually (by simp),hk.eventually (by simp),hg,hB,
    hq.tendsto.eventually (eventually_lt_nhds (lt_add_one (q z)))] with y h₁ h₂ hd hb hqB hy δ hδ
  let f := cutoff D hδ
  have hf : ContDiff ℝ 1 f := (smooth D hδ).of_le (by simp)
  have ht (v : ℂ) (hv : ‖v‖ = 1) (hle : q' v y ≤ q y) :
      cartanSq (blendField f H K y) (fderiv ℝ (blendField f H K) y v) ≤ B := by
    apply hb _ (bounds D hδ y)
    rw [derivativeBlend h₁ h₂ hf.contDiffAt]
    refine (norm_vel _ _ _ _ (bounds D hδ y) _).trans (add_le_add ?_ ?_)
    · exact hle.trans hqB.le
    · calc
        _ ≤ ‖fderiv ℝ f y‖ * (C * depth D y) := by
          apply mul_le_mul _ (hd hy) (norm_nonneg _) (norm_nonneg _)
          simpa only [hv,mul_one] using (fderiv ℝ f y).le_opNorm v
        _ = (‖fderiv ℝ f y‖ * depth D y) * C := by ring
        _ ≤ 4*C := mul_le_mul_of_nonneg_right (rate_depth D hδ y) hC
  exact add_le_add (ht 1 norm_one (le_max_left _ _)) (ht Complex.I Complex.norm_I (le_max_right _ _))

end
end ZilberPink.Energy.Dirichlet.Collar
