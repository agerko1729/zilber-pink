import ZilberPink.ParameterBranch

/-!
# Constancy of degree and simplicity of the roots off the deleted values
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

open Separation Polynomial
namespace Equation

variable {f : Poly} {t : ℂ}

theorem regular_value (hf : f ≠ 0) (hδ : f.discr ≠ 0) (ht : t ∉ branchValues f) :
    f.leadingCoeff.eval t ≠ 0 ∧ f.discr.eval t ≠ 0 := by
  constructor
  · intro hz
    exact ht (Finset.mem_union_left _ (Multiset.mem_toFinset.mpr
      ((mem_roots (leadingCoeff_ne_zero.mpr hf)).mpr hz)))
  intro hz
  exact ht (Finset.mem_union_right _ (Multiset.mem_toFinset.mpr ((mem_roots hδ).mpr hz)))

theorem simple_value (hd : 0 < f.natDegree) (h₁ : f.leadingCoeff.eval t ≠ 0) (h₂ : f.discr.eval t ≠ 0) :
    let p := f.map (evalRingHom t)
    p.natDegree = f.natDegree ∧ p.Separable := by
  let σ := evalRingHom t
  let p := f.map σ
  let r := f.resultant f.derivative f.natDegree (f.natDegree-1)
  have hr : σ r ≠ 0 := by
    rw [show r = _ from resultant_deriv (natDegree_pos_iff_degree_pos.mp hd),map_mul,map_mul,map_pow,map_neg,map_one]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) h₁) h₂
  obtain ⟨a,b,_,_,he⟩ := exists_mul_add_mul_eq_C_resultant f f.derivative le_rfl (natDegree_derivative_le f)
    (Or.inl hd.ne')
  have hu : p*(a.map σ)+p.derivative*(b.map σ) = C (σ r) := by
    simpa only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,← derivative_map] using
      congrArg (Polynomial.map σ) he
  refine ⟨natDegree_map_of_leadingCoeff_ne_zero _ h₁,?_⟩
  change IsCoprime p p.derivative
  refine ⟨C (σ r)⁻¹*a.map σ,C (σ r)⁻¹*b.map σ,?_⟩
  rw [mul_assoc,mul_assoc,mul_comm (a.map σ),mul_comm (b.map σ),← mul_add,hu,← C_mul,inv_mul_cancel₀ hr,C_1]

end Equation
end
end ZilberPink.Energy.Characters
