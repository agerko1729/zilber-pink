import ZilberPink.TubeEnvelopeOpen
import ZilberPink.AffinePointPolynomial
import ZilberPink.ChartSpecialization

/-!
# Complex polynomial consequences of approximation by algebraic tuples
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open AffinePrincipal
variable {k : ℕ} {u v : Vec k}

private theorem cons_one_specializes (h : Specialization.Specializes u v) :
    Specialization.Specializes (Fin.cons 1 u) (Fin.cons 1 v) := by
  apply Specialization.cons_of_transfer
  intro p
  rw [Polynomial.eval₂_at_one,Polynomial.eval₂_at_one]
  exact h _

/-- The specialization is with respect to the algebraic numbers.
The equation being transported may have arbitrary complex coefficients. -/
theorem specializes_zero_of_algebraic_approach (q : PrimeChart.Pol k)
    (ha : ∃ᶠ x in 𝓝 u, (∀ i, IsAlgebraic ℚ (x i)) ∧ MvPolynomial.eval x q = 0)
    (hs : Specialization.Specializes u v) : MvPolynomial.eval v q = 0 := by
  let p : PrimeChart.Pol k := 1
  have hp : p ≠ 0 := one_ne_zero
  have he : PrimeChart.ArithmeticProjection.Algebraic p := by
    intro i
    simp only [p,MvPolynomial.coeff_one]
    split
    · exact isAlgebraic_one
    exact isAlgebraic_zero
  let A := obj p hp
  let g := fun x : Vec k => (⟨x,by simp [region,p]⟩ : region p)
  let f : Vec k → A.X := into p ∘ g
  have hf : Continuous f :=
    (A.M.continuous_value.comp (points p).continuous).comp (continuous_id.subtype_mk _)
  have hz (x) : A.M.chart (0 : Fin (k+1)) (f x) = Fin.cons 1 x := chart_into p (g x)
  have hv (x) : (back p (f x)).val = x := congrArg Subtype.val (back_into p (g x))
  let S := {x : A.X | A.M.AlgebraicPoint x ∧ MvPolynomial.eval (back p x).val q = 0}
  have hd := (stable p he hp).closure_defined_of_algebraicPoint (S:=S) (fun _ hx => hx.1)
  have hm : f u ∈ closure S := by
    apply mem_closure_iff_nhds.mpr
    intro W hW
    obtain ⟨x,⟨hx,hq⟩,hw⟩ := (ha.and_eventually (hf.continuousAt.eventually hW)).exists
    refine ⟨f x,hw,A.M.algebraicPoint_of_chart (nonzero p _) ?_,by rwa [hv]⟩
    rw [hz]
    exact Fin.cases isAlgebraic_one hx
  have hu : f v ∈ A.M.arithmeticClosure {f u} := by
    apply (A.M.mem_arithmeticClosure_iff_chart (nonzero p _) (nonzero p _)).mpr
    rw [hz,hz]
    exact cons_one_specializes hs
  have h : f v ∈ closure S := A.M.arithmeticClosure_minimal hd (singleton_subset_iff.mpr hm) hu
  have hh : MvPolynomial.eval (back p (f v)).val q = 0 :=
    closure_minimal (s:=S) (fun _ hx => hx.2) (closed_zero p hp q) h
  rwa [hv] at hh

end
end ZilberPink.Coordinates
