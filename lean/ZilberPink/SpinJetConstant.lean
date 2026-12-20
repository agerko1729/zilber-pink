import ZilberPink.SpinJetIdentities

/-!
# Coherence of the arithmetic comparison over a connected disk
-/

namespace ZilberPink.Fuchsian.SpinSquare

open Matrix Coordinates Set Function Filter
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

open Infinitesimal
variable {r : ℕ} {δ : ArithmeticDerivation} {x : ℂ} {A B F : ℂ → Mat r} {f : ℂ → ℂ}

open MvPolynomial

theorem comparison_agrees {U : Set ℂ} (ho : IsOpen U) (hc : IsPreconnected U)
    {x y : ℂ} (hx : x ∈ U) (hy : y ∈ U) (hf : AnalyticOnNhd ℂ f U)
    (hF : ∀ t ∈ U, Sample δ F B t ∧ Sample δ F B (f t))
    {p : MvPolynomial (Fin 2) ℂ} (hp : ∀ᶠ t in 𝓝 x, eval ![t,f t] p = 0)
    (hn : ∃ᶠ t in 𝓝 x, eval ![t,f t] (pderiv 1 p) ≠ 0)
    (R : RationalChange r) {i j : Fin r} (he : ∀ t ∈ U, bridge F R.l t (f t) i j = 0) :
    ∀ t ∈ U, bridge F (deltaAction (discrepancy δ F B) R.l x (f x) -
      deltaAction (discrepancy δ F B) R.l y (f y)) t (f t) i j = 0 := by
  let T := fun x => deltaAction (discrepancy δ F B) R.l x (f x)
  let q := fun t => eval ![t,f t] (pderiv 1 p)
  have hv (a : MvPolynomial (Fin 2) ℂ) : AnalyticOnNhd ℂ (fun t => eval ![t,f t] a) U :=
    fun t ht => analytic_eval_branch (hf t ht) a
  have h₀ := (hv p).eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hc hx hp
  obtain ⟨d,hd⟩ := cleared_comparison (F:=F) (B:=B) (f:=f) δ p
  let a := fun s t => bridgeVariation F B R.l (T s) t (f t) i j
  let b := fun t => bridgeSpeed F R.l t (f t) i j * eval ![t,f t] d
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
  change bridge F (T x - T y) t (f t) i j = 0
  simpa only [bridge,mul_sub,sub_mul,Matrix.sub_apply] using sub_eq_zero.mpr h'

end
end ZilberPink.Fuchsian.SpinSquare
