import ZilberPink.QJCost
import ZilberPink.QTRationalArc

/-!
# From a uniform radical exponent to the trajectory order bound

The constants apply to all polynomial tests with complex
coefficients. Algebraicity is needed later for the lower
bound on the first nonzero Taylor coefficient.
-/

namespace ZilberPink.Separation

open MvPolynomial

variable {n d : ℕ} {A : PolyField n} {γ : ℂ → Fin n → ℂ}

theorem Follows.multiplicityBound_of_radicalBound (h : Follows γ A) (hr : RadicalBound n) :
    MultiplicityBound γ := by
  obtain ⟨C,a,hC⟩ := hr.nonzero_jet A
  refine ⟨C,a,fun p hn => ?_⟩
  obtain ⟨v,hv⟩ := ENat.ne_top_iff_exists.mp hn
  have ha : AnalyticAt ℂ (fun z => eval (γ z) p) 0 :=
    AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp h.1) p
  have he (j : ℕ) : iteratedDeriv j (fun t => eval (γ t) p) 0 = eval (γ 0) (lieIter A p j) :=
    (h.iterated p j).self_of_nhds
  have hex : ∃ j, eval (γ 0) (lieIter A p j) ≠ 0 := by
    by_contra! hh
    have hl : (↑(v+1) : ℕ∞) ≤ analyticOrderAt (fun z => eval (γ z) p) 0 :=
      (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero ha).mpr fun j _ => (he j).trans (hh j)
    have : v+1 ≤ v := by exact_mod_cast hl.trans hv.ge
    omega
  obtain ⟨j,hj,hne⟩ := hC p (γ 0) hex
  have hj' : v ≤ j := by
    by_contra! he'
    exact hne ((he j).symm.trans ((natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero ha).mp hv.le j he'))
  rw [← hv]
  exact_mod_cast hj'.trans hj

theorem MultiplicityBound.projection (hm : MultiplicityBound γ) (e : Fin d → Fin n) :
    MultiplicityBound (fun z => γ z ∘ e) := by
  obtain ⟨C,a,hC⟩ := hm
  refine ⟨C,a,fun p hn => ?_⟩
  have ht := hC (rename e p) (by simpa only [eval_rename] using hn)
  simp only [eval_rename] at ht
  have he : C*((rename e p).totalDegree+1)^a ≤ C*(p.totalDegree+1)^a := by
    gcongr
    exact totalDegree_rename_le e p
  exact ht.trans (by exact_mod_cast he)

theorem FollowsRational.multiplicityBound_of_radicalBound {F : Fin n → AlgPol n} {D : AlgPol n}
    (h : FollowsRational γ F D) (hr : RadicalBound (n+1)) : MultiplicityBound γ :=
  (h.withInverse.multiplicityBound_of_radicalBound hr).projection Fin.succ

end ZilberPink.Separation
