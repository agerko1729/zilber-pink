import ZilberPink.SpinJetConstant

/-!
# Arithmetic comparison of two fundamental matrices on different bases

This extends the local identity of SpinJetConstant to unrelated
coefficient matrices, one at each end of an algebraic correspondence.
-/

namespace ZilberPink.Fuchsian.SpinSquare.Cross

open Matrix Coordinates Set Function Filter
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

open Infinitesimal MvPolynomial
variable {r : ℕ} {δ : ArithmeticDerivation} {x : ℂ} {B C F G : ℂ → Mat r} {f : ℂ → ℂ}

def deltaAction (C D : ℂ → Mat r) (R : Mat r) (x y : ℂ) := D y * R - R * C x

def bridge (F G : ℂ → Mat r) (R : Mat r) (x y : ℂ) := G y * R * (F x)⁻¹

def bridgeSpeed (F G : ℂ → Mat r) (R : Mat r) (x y : ℂ) := deriv G y * R * (F x)⁻¹

def bridgeVariation (F G B C : ℂ → Mat r) (R M : Mat r) (x y : ℂ) :=
  C y * bridge F G R x y - bridge F G R x y * B x + bridge F G M x y

private theorem cancel_transport (D T U : Mat r) (h : IsUnit T.det) :
    T⁻¹ * (D*T+T*U) * T⁻¹ = T⁻¹ * D + U * T⁻¹ := by
  rw [mul_add,add_mul,←mul_assoc T⁻¹ T,nonsing_inv_mul _ h,one_mul,
    mul_assoc T⁻¹ (D*T),mul_assoc D,mul_nonsing_inv _ h,mul_one]

theorem motion_bridge {n : ℕ} {T U : Mat r} {g : ℂ → ℂ} (R : RationalChange r)
    (ht : Motion δ n x F (transportJet F B T)) (hu : Motion δ n (f x) G (transportJet G C U))
    (hd : (F x).det ≠ 0) (h : Drift δ n x f g) :
    Motion δ n x (fun t => bridge F G R.l t (f t))
      (fun t => bridgeVariation F G B C R.l (U*R.l-R.l*T) t (f t) + g t • bridgeSpeed F G R.l t (f t)) := by
  have hv := ((hu.comp h).mul (Motion.fixed R)).mul (ht.inv hd)
  refine hv.congr .rfl ?_
  filter_upwards [((continuous_id.matrix_det.continuousAt.comp ht.left.continuousAt).eventually_ne hd)]
    with t hd
  simp only [Function.comp_apply,transportJet,mul_zero,add_zero,bridgeVariation,bridge,bridgeSpeed]
  change (F t).det ≠ 0 at hd
  rw [cancel_transport (B t) (F t) T (isUnit_iff_ne_zero.mpr hd)]
  simp only [add_mul,mul_add,mul_sub,sub_mul,mul_neg,smul_mul_assoc,mul_assoc]
  abel

theorem analytic_bridgeSpeed (hf : AnalyticAt ℂ f x) (ht : Sample δ F B x) (hu : Sample δ G C (f x))
    (R : Mat r) : AnalyticAt ℂ (fun t => bridgeSpeed F G R t (f t)) x :=
  ((hu.source.deriv.comp hf).mul analyticAt_const).mul (LogDegree.analytic_inverse ht.source ht.det)

theorem analytic_bridgeVariation (hf : AnalyticAt ℂ f x) (ht : Sample δ F B x) (hu : Sample δ G C (f x))
    (R M : Mat r) : AnalyticAt ℂ (fun t => bridgeVariation F G B C R M t (f t)) x := by
  have h (T : Mat r) : AnalyticAt ℂ (fun t => bridge F G T t (f t)) x :=
    ((hu.source.comp hf).mul analyticAt_const).mul (LogDegree.analytic_inverse ht.source ht.det)
  exact (((hu.analytic.comp hf).mul (h R)).sub ((h R).mul ht.analytic)).add (h M)

theorem cleared_comparison (δ : ArithmeticDerivation) (p : MvPolynomial (Fin 2) ℂ) :
    ∃ d : MvPolynomial (Fin 2) ℂ, ∀ {x : ℂ} (R : RationalChange r) (i j : Fin r),
      AnalyticAt ℂ f x → Sample δ F B x → Sample δ G C (f x) →
      (∀ᶠ t in 𝓝 x, eval ![t,f t] p = 0) → (∀ᶠ t in 𝓝 x, bridge F G R.l t (f t) i j = 0) →
      ∀ᶠ t in 𝓝 x,
        eval ![t,f t] (pderiv 1 p) *
          bridgeVariation F G B C R.l (deltaAction (discrepancy δ F B) (discrepancy δ G C) R.l x (f x)) t (f t) i j =
          bridgeSpeed F G R.l t (f t) i j * eval ![t,f t] d := by
  obtain ⟨d,h⟩ := Drift.exists_plane δ p
  refine ⟨d,fun {x} R i j hf ht hu he hr => ?_⟩
  have hd := LogDegree.analytic_entry (analytic_bridgeSpeed hf ht hu R.l) i j
  apply Drift.implicit (δ:=δ) hf (analytic_eval_branch hf (pderiv 1 p)) hd
  · exact fun k => (h k).congr he .rfl
  intro n g hg
  have hh := motion_bridge R (ht.drift n) (hu.drift n) ht.det hg i j
  refine hh.congr hr (.of_forall fun t => ?_)
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,deltaAction]
  rw [mul_comm (g t)]

theorem comparison_agrees {U : Set ℂ} (ho : IsOpen U) (hc : IsPreconnected U)
    {x y : ℂ} (hx : x ∈ U) (hy : y ∈ U) (hf : AnalyticOnNhd ℂ f U)
    (hF : ∀ t ∈ U, Sample δ F B t ∧ Sample δ G C (f t))
    {p : MvPolynomial (Fin 2) ℂ} (hp : ∀ᶠ t in 𝓝 x, eval ![t,f t] p = 0)
    (hn : ∃ᶠ t in 𝓝 x, eval ![t,f t] (pderiv 1 p) ≠ 0)
    (R : RationalChange r) {i j : Fin r} (he : ∀ t ∈ U, bridge F G R.l t (f t) i j = 0) :
    ∀ t ∈ U, bridge F G (deltaAction (discrepancy δ F B) (discrepancy δ G C) R.l x (f x) -
      deltaAction (discrepancy δ F B) (discrepancy δ G C) R.l y (f y)) t (f t) i j = 0 := by
  let T := fun x => deltaAction (discrepancy δ F B) (discrepancy δ G C) R.l x (f x)
  let q := fun t => eval ![t,f t] (pderiv 1 p)
  have hv (a : MvPolynomial (Fin 2) ℂ) : AnalyticOnNhd ℂ (fun t => eval ![t,f t] a) U :=
    fun t ht => analytic_eval_branch (hf t ht) a
  have h₀ := (hv p).eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hc hx hp
  obtain ⟨d,hd⟩ := cleared_comparison (F:=F) (G:=G) (B:=B) (C:=C) (f:=f) δ p
  let a := fun s t => bridgeVariation F G B C R.l (T s) t (f t) i j
  let b := fun t => bridgeSpeed F G R.l t (f t) i j * eval ![t,f t] d
  have ha (s) : AnalyticOnNhd ℂ (a s) U := fun t ht => LogDegree.analytic_entry
    (analytic_bridgeVariation (hf t ht) (hF t ht).1 (hF t ht).2 _ _) _ _
  have hb : AnalyticOnNhd ℂ b U := fun t ht => (LogDegree.analytic_entry
    (analytic_bridgeSpeed (hf t ht) (hF t ht).1 (hF t ht).2 _) _ _).mul (hv d t ht)
  have hh (s) (hs : s ∈ U) : EqOn (fun t => q t * a s t) b U := by
    have hm := ho.eventually_mem hs
    refine ((hv _).mul (ha s)).eqOn_of_preconnected_of_eventuallyEq hb hc hs ?_
    exact hd R i j (hf s hs) (hF s hs).1 (hF s hs).2 (hm.mono fun _ h => h₀ h) (hm.mono he)
  obtain ⟨u,hu,hu'⟩ := (hn.and_eventually (ho.eventually_mem hx)).exists
  have heq : EqOn (a x) (a y) U := by
    apply (ha x).eqOn_of_preconnected_of_eventuallyEq (ha y) hc hu'
    filter_upwards [ho.eventually_mem hu',(hv _ u hu').continuousAt.eventually_ne hu] with t ht hq
    exact mul_left_cancel₀ hq ((hh x hx ht).trans (hh y hy ht).symm)
  intro t ht
  have h := heq ht
  simp only [a,bridgeVariation,Matrix.add_apply] at h
  have h' := add_left_cancel h
  change bridge F G (T x - T y) t (f t) i j = 0
  simpa only [bridge,mul_sub,sub_mul,Matrix.sub_apply] using sub_eq_zero.mpr h'

end
end ZilberPink.Fuchsian.SpinSquare.Cross
