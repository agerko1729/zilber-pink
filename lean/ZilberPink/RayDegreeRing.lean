import ZilberPink.RayDegreeTerms

/-!
# Finite sums and products of polynomials with analytic coefficients
-/

namespace ZilberPink.Coordinates.JointCusp.RayDegree

open Function Set Filter
open scoped Topology
noncomputable section

namespace Polynomial
variable {k d : ℕ} {R : ℝ} {f g : Expr k d}

theorem add (hf : Polynomial f R) (hg : Polynomial g R) :
    Polynomial (fun x Y => f x Y + g x Y) R := by
  obtain ⟨A,S,p,c,hc,he⟩ := hf
  obtain ⟨B,T,q,b,hb,he'⟩ := hg
  refine ⟨A ⊕ B,S.disjSum T,Sum.elim p q,Sum.elim c b,?_,fun x Y => ?_⟩
  · rintro (a | a) ha
    · exact hc _ (by simpa using ha)
    exact hb _ (by simpa using ha)
  dsimp only
  rw [he,he',value,value,value,Finset.sum_disjSum]
  rfl

theorem mul (hf : Polynomial f R) (hg : Polynomial g R) :
    Polynomial (fun x Y => f x Y * g x Y) R := by
  obtain ⟨A,S,p,c,hc,he⟩ := hf
  obtain ⟨B,T,q,b,hb,he'⟩ := hg
  refine ⟨A × B,S ×ˢ T,fun j => p j.1 + q j.2,fun j x => c j.1 x * b j.2 x,?_,fun x Y => ?_⟩
  · intro j hj x hx
    obtain ⟨hl,hr⟩ := Finset.mem_product.mp hj
    exact (hc _ hl x hx).mul (hb _ hr x hx)
  dsimp only
  rw [he,he',value,value,value,Finset.sum_product,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [mon,Pi.add_apply,pow_add,Finset.prod_mul_distrib,Complex.ofReal_mul]
  ring

theorem sub (hf : Polynomial f R) (hg : Polynomial g R) :
    Polynomial (fun x Y => f x Y - g x Y) R := by
  simpa only [neg_one_mul,sub_eq_add_neg] using hf.add ((const (-1)).mul hg)

end Polynomial
end
end ZilberPink.Coordinates.JointCusp.RayDegree
