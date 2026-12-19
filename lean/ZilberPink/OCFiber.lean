import ZilberPink.OCMaximal
import ZilberPink.GenericProjection
import ZilberPink.AlgebraicScalarDensity

/-!
# Infinite coordinate projections contain algebraic values

Lift a small line segment through a generic point of an
irreducible subset. This method works for arbitrary
collections of equations with one nonvanishing condition.
-/

namespace ZilberPink.OrbitDescent

open Set MvPolynomial Filter
open scoped Topology

variable {I : Type}

def patches (E : Set (MvPolynomial I ℂ)) (d : MvPolynomial I ℂ) : Set (I → ℂ) :=
  {x | (∀ p ∈ E, eval x p = 0) ∧ eval x d ≠ 0}

private theorem project_unit (i : I) {S : Set (I → ℂ)} (h : ((fun x => x i) '' S).Infinite) (a : ℂ) :
    (fun _ : Unit => a) ∈ zeroLocus ℂ (vanishingIdeal ℂ ((fun x => x ∘ (fun _ : Unit => i)) '' S)) := by
  intro p hp
  let q := eval₂ Polynomial.C (fun _ => Polynomial.X) p
  have he (t : ℂ) : q.eval t = eval (fun _ => t) p := by
    have hh : (Polynomial.evalRingHom t).comp (eval₂Hom Polynomial.C (fun _ : Unit => Polynomial.X)) =
        eval (fun _ => t) := by ext <;> simp
    exact DFunLike.congr_fun hh p
  have hz : q = 0 := Polynomial.eq_zero_of_infinite_isRoot q (h.mono (by
    rintro _ ⟨x, hx, rfl⟩
    change q.eval (x i) = 0
    rw [he]
    exact hp _ ⟨x, hx, rfl⟩))
  change eval (fun _ => a) p = 0
  rw [← he, hz, Polynomial.eval_zero]

theorem exists_algebraic_coordinate [Finite I] {E : Set (MvPolynomial I ℂ)} {d : MvPolynomial I ℂ}
    (i : I) (h : ((fun x => x i) '' patches E d).Infinite) :
    ∃ x ∈ patches E d, IsAlgebraic ℚ (x i) := by
  classical
  letI := Fintype.ofFinite I
  obtain ⟨S, hs, hi, hp⟩ := exists_prime_of_infinite (fun x => x i) h
  let u : Unit → I := fun _ => i
  obtain ⟨x, hx, hl⟩ := Elimination.exists_arc_lift hp u (fun _ _ _ => Subsingleton.elim _ _)
  let f : ℂ → (Unit → ℂ) := fun t _ => x i + t
  obtain ⟨g, hg, he, hh⟩ := hl f (analyticAt_pi_iff.mpr fun _ => analyticAt_const.add analyticAt_id)
    (funext fun _ => add_zero _) (.of_forall fun t => project_unit i hi (x i + t))
  have hc : ContinuousAt (fun t => eval (g t) d) 0 := d.continuous_eval.continuousAt.comp hg.continuousAt
  have hn : eval (g 0) d ≠ 0 := by rw [he]; exact (hs hx).2
  have hv : ∀ᶠ t in 𝓝 0, g t ∈ patches E d ∧ g t i = x i + t := by
    filter_upwards [hh, hc.eventually_ne hn] with t h₁ h₂
    exact ⟨⟨fun p hp => h₁.1 p (fun y hy => (hs hy).1 p hp), h₂⟩, congrFun h₁.2 ()⟩
  have ht : Tendsto (fun a => a - x i) (𝓝 (x i)) (𝓝 0) := by
    simpa only [id_eq, sub_self] using (continuous_id.sub (continuous_const (y := x i))).tendsto (x i)
  obtain ⟨a, ⟨ha, he'⟩, hA⟩ := Specialization.algebraic_near (x i) (ht.eventually hv)
  refine ⟨g (a - x i), ha, ?_⟩
  rw [he', add_sub_cancel]
  exact hA

end ZilberPink.OrbitDescent
