import ZilberPink.ABLRelations
import ZilberPink.ABIMonomials
import ZilberPink.ABLRanks

/-!
# Projected integral monomials in the complex quotient

Rationality of the group makes all relations among the
projected monomials defined over the rationals.
-/

namespace ZilberPink.Coordinates.Jets

open Module Set MvPolynomial
noncomputable section

variable {r : ℕ} (G : Set (Mat r)) (d : ℕ)

def integralPolynomials : Submodule ℤ (groupPolynomials G d) := Submodule.span ℤ (range (monomialOn G d))

instance integralPolynomials_finite : Module.Finite ℤ (integralPolynomials G d) :=
  Module.Finite.of_fg (Submodule.fg_span (finite_range _))

instance integralPolynomials_free : Module.Free ℤ (integralPolynomials G d) :=
  Module.free_of_finite_type_torsion_free'

theorem integral_equivariant (hG : RationalGroup G) (v : integralPolynomials G d) (σ : ℂ ≃+* ℂ) (B : G) :
    v.val.val ⟨B.val.map σ,hG.map_mem σ B.property⟩ = σ (v.val.val B) := by
  obtain ⟨v,hv⟩ := v
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨a,rfl⟩ := hv
    change eval (σ.toRingHom ∘ EndHodge.pack B.val) (monomial a.val 1) =
      σ.toRingHom (eval (EndHodge.pack B.val) (monomial a.val 1))
    rw [MvPolynomial.map_eval,map_monomial,map_one σ.toRingHom]
  | zero => simp
  | add u v _ _ hu hv => simpa only [Submodule.coe_add,Pi.add_apply,map_add] using congrArg₂ (· + ·) hu hv
  | smul c v _ hv => simpa only [Submodule.coe_smul_of_tower,Pi.smul_apply,map_zsmul] using congrArg (c • ·) hv

end
end ZilberPink.Coordinates.Jets
