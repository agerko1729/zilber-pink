import ZilberPink.SpinJetConstant
import ZilberPink.ComplexRational

/-!
# Comparison through a partial rational Hodge map

The jet identity of SpinJetConstant also works for singular constant
matrices, including maps that vanish on every block but one.
-/

namespace ZilberPink.Fuchsian.SpinSquare.Permuted

open Matrix Coordinates Set Function Filter
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

open Infinitesimal
variable {r : ℕ} {δ : ArithmeticDerivation} {x : ℂ} {B F : ℂ → Mat r} {f : ℂ → ℂ}

private theorem fixed {n : ℕ} (R : Mat r) (h : ∀ σ : ℂ ≃+* ℂ, R.map σ = R) :
    Motion δ n x (fun _ => R) (fun _ => 0) := by
  intro i j
  have he : δ (R i j) = 0 := by
    obtain ⟨q,hq⟩ := rational_of_fixed (x:=R i j) (fun σ => congrFun (congrFun (h σ) i) j)
    rw [←hq];exact δ.kills (isAlgebraic_algebraMap q)
  simpa only [he,Matrix.zero_apply] using Drift.const (δ:=δ) (n:=n) (x:=x) (R i j)

private theorem cancel_transport (D T U : Mat r) (h : IsUnit T.det) :
    T⁻¹ * (D*T+T*U) * T⁻¹ = T⁻¹ * D + U * T⁻¹ := by
  rw [mul_add,add_mul,←mul_assoc T⁻¹ T,nonsing_inv_mul _ h,one_mul,
    mul_assoc T⁻¹ (D*T),mul_assoc D,mul_nonsing_inv _ h,mul_one]

theorem motion_bridge {n : ℕ} {T U : Mat r} {g : ℂ → ℂ} (R : Mat r) (hR : ∀ σ : ℂ ≃+* ℂ, R.map σ = R)
    (ht : Motion δ n x F (transportJet F B T)) (hu : Motion δ n (f x) F (transportJet F B U))
    (hd : (F x).det ≠ 0) (h : Drift δ n x f g) :
    Motion δ n x (fun t => bridge F R t (f t))
      (fun t => bridgeVariation F B R (U*R-R*T) t (f t) + g t • bridgeSpeed F R t (f t)) := by
  have hv := ((hu.comp h).mul (fixed R hR)).mul (ht.inv hd)
  refine hv.congr .rfl ?_
  filter_upwards [((continuous_id.matrix_det.continuousAt.comp ht.left.continuousAt).eventually_ne hd)]
    with t hd
  simp only [Function.comp_apply,transportJet,mul_zero,add_zero,bridgeVariation,bridge,bridgeSpeed]
  change (F t).det ≠ 0 at hd
  rw [cancel_transport (B t) (F t) T (isUnit_iff_ne_zero.mpr hd)]
  simp only [add_mul,mul_add,mul_sub,sub_mul,mul_neg,smul_mul_assoc,mul_assoc]
  abel

open MvPolynomial

theorem cleared_comparison (δ : ArithmeticDerivation) (p : MvPolynomial (Fin 2) ℂ) :
    ∃ d : MvPolynomial (Fin 2) ℂ, ∀ {x : ℂ} (R : Mat r) (_ : ∀ σ : ℂ ≃+* ℂ, R.map σ = R) (i j : Fin r),
      AnalyticAt ℂ f x → Sample δ F B x → Sample δ F B (f x) →
      (∀ᶠ t in 𝓝 x, eval ![t,f t] p = 0) → (∀ᶠ t in 𝓝 x, bridge F R t (f t) i j = 0) →
      ∀ᶠ t in 𝓝 x,
        eval ![t,f t] (pderiv 1 p) *
          bridgeVariation F B R (deltaAction (discrepancy δ F B) R x (f x)) t (f t) i j =
          bridgeSpeed F R t (f t) i j * eval ![t,f t] d := by
  obtain ⟨d,h⟩ := Drift.exists_plane δ p
  refine ⟨d,fun {x} R hR i j hf ht hu he hr => ?_⟩
  have hd := LogDegree.analytic_entry (analytic_bridgeSpeed hf ht hu R) i j
  apply Drift.implicit (δ:=δ) hf (analytic_eval_branch hf (pderiv 1 p)) hd
  · exact fun k => (h k).congr he .rfl
  intro n g hg
  have hh := motion_bridge R hR (ht.drift n) (hu.drift n) ht.det hg i j
  refine hh.congr hr (.of_forall fun t => ?_)
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,deltaAction]
  rw [mul_comm (g t)]

theorem comparison_agrees {U : Set ℂ} (ho : IsOpen U) (hc : IsPreconnected U)
    {x y : ℂ} (hx : x ∈ U) (hy : y ∈ U) (hf : AnalyticOnNhd ℂ f U)
    (hF : ∀ t ∈ U, Sample δ F B t ∧ Sample δ F B (f t))
    {p : MvPolynomial (Fin 2) ℂ} (hp : ∀ᶠ t in 𝓝 x, eval ![t,f t] p = 0)
    (hn : ∃ᶠ t in 𝓝 x, eval ![t,f t] (pderiv 1 p) ≠ 0)
    (R : Mat r) (hR : ∀ σ : ℂ ≃+* ℂ, R.map σ = R) {i j : Fin r} (he : ∀ t ∈ U, bridge F R t (f t) i j = 0) :
    ∀ t ∈ U, bridge F (deltaAction (discrepancy δ F B) R x (f x) -
      deltaAction (discrepancy δ F B) R y (f y)) t (f t) i j = 0 := by
  let T := fun x => deltaAction (discrepancy δ F B) R x (f x)
  let q := fun t => eval ![t,f t] (pderiv 1 p)
  have hv (a : MvPolynomial (Fin 2) ℂ) : AnalyticOnNhd ℂ (fun t => eval ![t,f t] a) U :=
    fun t ht => analytic_eval_branch (hf t ht) a
  have h₀ := (hv p).eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hc hx hp
  obtain ⟨d,hd⟩ := cleared_comparison (F:=F) (B:=B) (f:=f) δ p
  let a := fun s t => bridgeVariation F B R (T s) t (f t) i j
  let b := fun t => bridgeSpeed F R t (f t) i j * eval ![t,f t] d
  have ha (s) : AnalyticOnNhd ℂ (a s) U := fun t ht => LogDegree.analytic_entry
    (analytic_bridgeVariation (hf t ht) (hF t ht).1 (hF t ht).2 _ _) _ _
  have hb : AnalyticOnNhd ℂ b U := fun t ht => (LogDegree.analytic_entry
    (analytic_bridgeSpeed (hf t ht) (hF t ht).1 (hF t ht).2 _) _ _).mul (hv d t ht)
  have hh (s) (hs : s ∈ U) : EqOn (fun t => q t * a s t) b U := by
    have hm := ho.eventually_mem hs
    refine ((hv _).mul (ha s)).eqOn_of_preconnected_of_eventuallyEq hb hc hs ?_
    exact hd R hR i j (hf s hs) (hF s hs).1 (hF s hs).2 (hm.mono fun _ h => h₀ h) (hm.mono he)
  obtain ⟨u,hu,hu'⟩ := (hn.and_eventually (ho.eventually_mem hx)).exists
  have heq : EqOn (a x) (a y) U := by
    apply (ha x).eqOn_of_preconnected_of_eventuallyEq (ha y) hc hu'
    filter_upwards [ho.eventually_mem hu',(hv _ u hu').continuousAt.eventually_ne hu] with t ht hq
    exact mul_left_cancel₀ hq ((hh x hx ht).trans (hh y hy ht).symm)
  intro t ht
  have h := heq ht
  simp only [a,bridgeVariation,Matrix.add_apply] at h
  have h' := add_left_cancel h
  change bridge F (T x - T y) t (f t) i j = 0
  simpa only [bridge,mul_sub,sub_mul,Matrix.sub_apply] using sub_eq_zero.mpr h'

end
end ZilberPink.Fuchsian.SpinSquare.Permuted
