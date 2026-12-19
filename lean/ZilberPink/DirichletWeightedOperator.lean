import ZilberPink.DirichletWeightedScalar

/-!
# Linear tests for the reciprocal variation inequality
-/

namespace ZilberPink.Energy.Dirichlet.Weighted

open Function Filter Set MeasureTheory
open scoped Topology ContDiff
noncomputable section

def operator (c : ℂ) (f : ℂ → ℝ) (z : ℂ) :=
  Weak.lap f z + 4 * (c.re * D 1 f z - c.im * D Complex.I f z) + 2 * ‖c‖^2 * f z

def Distribution (U : Set ℂ) (e : ℂ → ℝ) : Prop :=
  ∀ (c : ℂ) (f : ℂ → ℝ), ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ U →
    (∀ y,0 ≤ f y) → 0 ≤ ∫ y, operator (-c) f y * e y

variable {f : ℂ → ℝ} {z : ℂ}

theorem variation_of_operator (hp : 0 < f z) (hl : ∀ c, 0 ≤ operator c f z) :
    2 * (Weak.partialDeriv 1 f z ^ 2 + Weak.partialDeriv Complex.I f z ^ 2) ≤ f z * Weak.lap f z := by
  have he : f z * operator (-(drift f z)) f z =
      f z * Weak.lap f z - 2*(D 1 f z ^ 2 + D Complex.I f z ^ 2) := by
    rw [operator,norm_neg,Complex.sq_norm,Complex.normSq_apply,Complex.neg_re,Complex.neg_im]
    simp only [drift]
    field_simp
    ring
  exact sub_nonneg.mp (he ▸ mul_nonneg hp.le (hl _))

theorem operator_shift (c : ℂ) (f : ℂ → ℝ) (a : ℝ) (z : ℂ) :
    operator c (fun y => f y+a) z = operator c f z + 2 * ‖c‖^2 * a := by
  have he (v : ℂ) : D v (fun y => f y+a) = D v f := by
    funext x
    simp only [D,fderiv_add_const]
  change D 1 (D 1 _) z + D Complex.I (D Complex.I _) z + _ + _ =
    D 1 (D 1 _) z + D Complex.I (D Complex.I _) z + _ + _ + _
  simp only [he]
  ring

theorem contDiff_D (hf : ContDiff ℝ ∞ f) (v : ℂ) : ContDiff ℝ ∞ (D v f) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem contDiff_operator (hf : ContDiff ℝ ∞ f) (c : ℂ) : ContDiff ℝ ∞ (operator c f) :=
  (((contDiff_D (contDiff_D hf 1) 1).add (contDiff_D (contDiff_D hf Complex.I) Complex.I)).add
    (contDiff_const.mul ((contDiff_const.mul (contDiff_D hf 1)).sub
      (contDiff_const.mul (contDiff_D hf Complex.I))))).add (contDiff_const.mul hf)

theorem operator_zero (c : ℂ) (hz : z ∉ tsupport f) : operator c f z = 0 := by
  have hd (v : ℂ) : z ∉ tsupport (D v f) := fun h => hz (tsupport_fderiv_apply_subset ℝ v h)
  change D 1 (D 1 _) z + D Complex.I (D Complex.I _) z + _ + _ = _
  have hh {g : ℂ → ℝ} (h : z ∉ tsupport g) (v : ℂ) : D v g z = 0 := by
    rw [D,fderiv_of_notMem_tsupport ℝ h]
    rfl
  have h0 : f z = 0 := notMem_support.mp fun h => hz (subset_closure h)
  simp only [hh (hd _),hh hz,h0,mul_zero,sub_zero,add_zero]

theorem Distribution.mono {U V : Set ℂ} {e g : ℂ → ℝ} (h : Distribution U e)
    (hv : V ⊆ U) (he : EqOn e g V) : Distribution V g := by
  intro c f hf hc ht hn
  refine (h c f hf hc (ht.trans hv) hn).trans_eq (integral_congr_ae (.of_forall fun y => ?_))
  change operator (-c) f y * e y = operator (-c) f y * g y
  by_cases hy : y ∈ tsupport f
  · rw [he (ht hy)]
  rw [operator_zero _ hy,zero_mul,zero_mul]

theorem operator_reflect (hf : ContDiff ℝ ∞ f) (c x y : ℂ) :
    operator (-c) (fun t => f (x-t)) y = operator c f (x-y) := by
  have he {g : ℂ → ℝ} (hg : ContDiff ℝ ∞ g) (v : ℂ) :
      D v (fun t => g (x-t)) = -(fun t => D v g (x-t)) := by
    funext w
    have hh := (hg.differentiable (by simp) (x-w)).hasFDerivAt.comp w
      ((hasFDerivAt_id w).const_sub x)
    change fderiv ℝ (g ∘ (x-·)) w v = _
    rw [hh.fderiv]
    simp [D]
  have hh (v : ℂ) : D v (D v (fun t => f (x-t))) y = D v (D v f) (x-y) := by
    rw [he hf,D,fderiv_neg,ContinuousLinearMap.neg_apply]
    change - D v (fun t => D v f (x-t)) y = _
    rw [he (contDiff_D hf v)]
    simp only [Pi.neg_apply,neg_neg]
  change D 1 (D 1 _) y + D Complex.I (D Complex.I _) y + _ + _ =
    D 1 (D 1 _) (x-y) + D Complex.I (D Complex.I _) (x-y) + _ + _
  rw [hh,hh,he hf,he hf]
  simp only [Pi.neg_apply,Complex.neg_re,Complex.neg_im,neg_mul_neg,norm_neg]

end
end ZilberPink.Energy.Dirichlet.Weighted
