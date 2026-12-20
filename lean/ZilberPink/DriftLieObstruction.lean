import ZilberPink.DriftLieCriterion
import ZilberPink.DriftLieTangent

/-!
# A finite integer Jacobian obstruction at a special point

This is an existence statement about polynomials vanishing on the
tuple of the parameter and frame entries. It gives no size or degree
bound for these relations.
-/

namespace ZilberPink.Fuchsian.SpinSquare

open Matrix Coordinates Filter Set Function Infinitesimal
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r n : ℕ} {δ : ArithmeticDerivation} {F : ℂ → Mat r} {x : ℂ}

open AffineLine PlaneVariation Permuted
variable {P : Finset ℂ} {W : Variation (model P) r} {i : Space P}

namespace LieTest
open ArithmeticDerivation.IntegerRelations

variable {A : ℂ → Mat r} (C : Realization W A)
    (hp : ∀ t ∈ P, IsAlgebraic ℚ t) (hr : Regular P A) (ha : ArithmeticRegular P A)
    (hf : FlatForm.Adapted C (fun _ => 1))

include hp hr ha hf

theorem not_special_of_tangent {b : ℂ} (hb : b ≠ 0) {Z : Mat r} (hz : Z ∈ lie (normalizer (W.pointLieSpace i)))
    (ht : velocity (C.C i) (coord i) b Z ∈ Specialization.relationTangent (state (coord i) (C.C i (coord i)))) :
    point i ∉ W.data.special := by
  obtain ⟨δ,hd,he⟩ := (velocity_iff (C.equation_near i).self_of_nhds.1 b Z).mp ht
  exact not_special C hp hr ha hf (hd.trans_ne hb) (he.symm ▸ hz)

theorem integer_obstruction (hi : point i ∈ W.data.special) :
    let y := state (coord i) (C.C i (coord i))
    ∃ q : Fin (r*r+1) → MvPolynomial (Fin (r*r+1)) ℤ, (∀ j, value y (q j) = 0) ∧
      ∀ (b : ℂ), b ≠ 0 → ∀ Z ∈ lie (normalizer (W.pointLieSpace i)), ∃ j,
        fderiv ℂ (fun v => MvPolynomial.eval v (lift (q j))) y (velocity (C.C i) (coord i) b Z) ≠ 0 := by
  let y := state (coord i) (C.C i (coord i))
  obtain ⟨q,hq,ht⟩ := finite_integer_equations y
  refine ⟨q,hq,fun b hb Z hZ => ?_⟩
  by_contra! hn
  exact not_special_of_tangent C hp hr ha hf hb hZ ((ht _).mpr hn) hi

end LieTest

end
end ZilberPink.Fuchsian.SpinSquare
