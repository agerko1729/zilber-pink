import ZilberPink.CuspFaceSlope
import ZilberPink.CuspGeneralPair

/-!
# Separation in the compact annulus from each algebraic point
-/

namespace ZilberPink.Legendre.CuspFace

open Filter Set Polynomial AtInfinity
open scoped Topology
noncomputable section

open CM CuspBalance CuspBranches RatioLog

theorem eval_bound (R : ℝ) (p : Polynomial ℂ) :
    ∃ A : ℝ, 0 < A ∧ ∀ x, ‖x‖ ≤ R → ‖p.eval x‖ ≤ A := by
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0:ℂ) R).bddAbove_image p.continuous.norm.continuousOn
  exact ⟨max 1 B,zero_lt_one.trans_le (le_max_left ..),fun x hx =>
    (hB ⟨x,by simpa using hx,rfl⟩).trans (le_max_right ..)⟩

private theorem binomial_bound (R : ℝ) (e : ℕ) (c : ℂ) (hc : c ≠ 0) :
    ∃ A : ℝ, 0 < A ∧ ∀ x, ‖x‖ ≤ R → ‖1-(c^e)⁻¹*x^e‖ ≤ A*‖x-c‖ := by
  let p := 1-C (c^e)⁻¹ * X^e
  have hp : p.IsRoot c := by simp [IsRoot,p,hc]
  obtain ⟨q,hq⟩ := dvd_iff_isRoot.mpr hp
  obtain ⟨A,hA,ha⟩ := eval_bound R q
  refine ⟨A,hA,fun x hx => ?_⟩
  have he := congrArg (eval x) hq
  simp only [p,eval_sub,eval_mul,eval_one,eval_C,eval_X,eval_pow] at he
  rw [he,norm_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (ha x hx) (norm_nonneg _)

def Balanced (R : ℝ) (a : ℕ × ℕ) (n : ℕ) (v : ℂ) : Prop :=
  ∃ x y t, Dominant n x y ∧ ¬ Matched (limitDet a.1 a.2) (jInvariant x) (jInvariant y) ∧
    jInvariant x = t^a.2 ∧ jInvariant y = v*t^a.1 ∧ Annulus R t v

theorem root_gap (R : ℝ) {a : ℕ × ℕ} (hd : 0 < a.1) (he : 0 < a.2) {c : ℂ} (hc : IsAlgebraic ℚ c) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ n : ℕ in atTop, ∀ v, Balanced R a n v → 1 ≤ A*rate n*‖v-c‖ := by
  by_cases hn : c = 0
  · refine ⟨Real.exp R,Real.exp_pos _,.of_forall fun n v h => ?_⟩
    obtain ⟨_,_,_,_,_,_,_,hv⟩ := h
    rw [hn,sub_zero]
    calc
      _ = Real.exp R * Real.exp (-R) := by rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
      _ ≤ _ := mul_le_mul (le_mul_of_one_le_right (Real.exp_pos _).le (rate_one n)) hv.lower
        (Real.exp_pos _).le (mul_nonneg (Real.exp_pos _).le (rate_pos n).le)
  let u := (c^a.2)⁻¹
  obtain ⟨B,hB,hb⟩ := CuspGeneral.gap_factor hd he (u:=u) (inv_ne_zero (pow_ne_zero _ hn)) (hc.pow _).inv
  obtain ⟨D,hD,hg⟩ := binomial_bound (Real.exp R) a.2 c hn
  refine ⟨B*D,mul_pos hB hD,?_⟩
  filter_upwards [hb] with n hb v h
  obtain ⟨x,y,t,hxy,hm,hx,hy,ht⟩ := h
  have hw := (le_max_left ..).trans (hb x y hxy hm)
  rw [hx,hy,size,max_eq_right (by rw [norm_pow]; exact one_le_pow₀ ht.large)] at hw
  have hpow : (t^a.1)^a.2 = (t^a.2)^a.1 := by rw [← pow_mul,← pow_mul,Nat.mul_comm]
  have hj : (t^a.2)^a.1 - u*(v*t^a.1)^a.2 = (t^a.2)^a.1*(1-u*v^a.2) := by
    rw [mul_pow,hpow]
    ring
  rw [hj,norm_mul,norm_pow (t^a.2)] at hw
  have hr := rate_pos n
  have hp : 0 < ‖t^a.2‖^a.1 := by rw [norm_pow]; have := ht.large; positivity
  have h₁ : 1 ≤ B*rate n*‖1-u*v^a.2‖ := le_of_mul_le_mul_left (by linarith only [hw]) hp
  have h₂ := mul_le_mul_of_nonneg_left (hg v ht.upper) (mul_nonneg hB.le hr.le)
  unfold u at h₁
  linarith only [h₁,h₂]

end
end ZilberPink.Legendre.CuspFace
