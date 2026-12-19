import ZilberPink.LegendreGraphEquation
import ZilberPink.HeightPartial

/-!
# A polynomial equation with simple roots on an open part of the branch

If the vertical partial vanishes on the branch, differentiate
the equation in that coordinate and reduce the degree. A
polynomial independent of that coordinate vanishing on the
whole graph germ must be zero.
-/

namespace ZilberPink.Legendre.PlaneGraph

open MvPolynomial Filter Set
open scoped Topology
noncomputable section

variable {x : ℂ} {y : ℂ → ℂ} {p : MvPolynomial (Fin 2) ℂ}

private theorem degree_lt (hp : p.totalDegree ≠ 0) : (pderiv 1 p).totalDegree < p.totalDegree := by
  apply lt_of_le_of_lt (b := p.totalDegree - 1) _ (by omega)
  apply Finset.sup_le
  intro e he
  have hc := mem_support_iff.mp he
  rw [Precision.coeff_pderiv] at hc
  have hd := le_totalDegree (mem_support_iff.mpr (left_ne_zero_of_mul hc))
  change (e + Finsupp.single 1 1).degree ≤ p.totalDegree at hd
  rw [map_add,Finsupp.degree_single] at hd
  change e.degree ≤ p.totalDegree - 1
  omega

private theorem eq_zero_of_partial (he : ∀ᶠ t in 𝓝 0, eval ![x+t,y t] p = 0) (hp : pderiv 1 p = 0) :
    p = 0 := by
  have hc (u v w : ℂ) : eval ![u,v] p = eval ![u,w] p := by
    have hd (z : ℂ) : HasDerivAt (fun q => eval ![u,q] p) 0 z := by
      simpa only [id_eq,mul_zero,hp,map_zero,zero_mul,add_zero] using
        hasDerivAt_value p (hasDerivAt_const z u) (hasDerivAt_id z)
    exact is_const_of_deriv_eq_zero (fun z => (hd z).differentiableAt) (fun z => (hd z).deriv) v w
  have hu (v : ℂ) : AnalyticOnNhd ℂ (fun t => eval ![x+t,v] p) univ := by
    intro t _
    apply AnalyticAt.aeval_mvPolynomial
    intro i
    fin_cases i
    · exact analyticAt_const.add analyticAt_id
    · exact analyticAt_const
  apply MvPolynomial.funext
  intro v
  have ha : (fun t => eval ![x+t,v 1] p) =ᶠ[𝓝 0] fun _ => 0 :=
    he.mono fun t ht => (hc _ _ _).trans ht
  have hz := (hu (v 1)).eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const isPreconnected_univ
    (mem_univ (0:ℂ)) ha (mem_univ (v 0-x))
  have hv : ![x + (v 0-x),v 1] = v := by ext i; fin_cases i <;> simp
  change eval ![x + (v 0-x),v 1] p = 0 at hz
  rwa [hv,← (eval v).map_zero] at hz

theorem frequently_simple (hp : p ≠ 0) (he : ∀ᶠ t in 𝓝 0, eval ![x+t,y t] p = 0) :
    ∃ q : MvPolynomial (Fin 2) ℂ, (∀ᶠ t in 𝓝 0, eval ![x+t,y t] q = 0) ∧
      ∃ᶠ t in 𝓝 0, eval ![x+t,y t] (pderiv 1 q) ≠ 0 := by
  generalize hn : p.totalDegree = n
  induction n using Nat.strong_induction_on generalizing p with
  | h n ih =>
    by_cases hq : ∃ᶠ t in 𝓝 0, eval ![x+t,y t] (pderiv 1 p) ≠ 0
    · exact ⟨p,he,hq⟩
    have hf : pderiv 1 p ≠ 0 := fun h => hp (eq_zero_of_partial he h)
    have hd : p.totalDegree ≠ 0 := by
      intro h
      apply hf
      rw [totalDegree_eq_zero_iff_eq_C.mp h,pderiv_C]
    have hr : ∀ᶠ t in 𝓝 0, eval ![x+t,y t] (pderiv 1 p) = 0 := by simpa using not_frequently.mp hq
    exact ih _ (hn ▸ degree_lt hd) hf hr rfl

end
end ZilberPink.Legendre.PlaneGraph
