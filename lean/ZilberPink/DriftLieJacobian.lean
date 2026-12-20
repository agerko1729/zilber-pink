import ZilberPink.DriftLieExact

/-!
# A finite transverse Jacobian characterizes transcendental special points

The converse uses the moving adjoint and the arithmetic bracket.
At an algebraic parameter the Jacobian condition alone is automatic
from the minimal polynomial of the parameter.
-/

namespace ZilberPink.Fuchsian.SpinSquare.Permuted.ArithFrame

open Matrix Coordinates AffineLine Filter Set Function
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {P : Finset ℂ} {r : ℕ} {V : Variation (model P) r} {z i : Space P}
  {D : V.MonodromySplit (smooth P) z} (E : ArithFrame D)

open LieTest ArithmeticDerivation.IntegerRelations

theorem special_iff_obstruction (hi : ¬ IsAlgebraic ℚ (coord i)) :
    let y := state (coord i) (E.C.C i (coord i))
    point i ∈ D.moving.variation.data.special ↔
      ∃ q : Fin (D.s*D.s+1) → MvPolynomial (Fin (D.s*D.s+1)) ℤ, (∀ j, value y (q j) = 0) ∧
        ∀ (b : ℂ), b ≠ 0 → ∀ Z ∈ lie (normalizer (D.moving.variation.pointLieSpace i)), ∃ j,
          fderiv ℂ (fun v => MvPolynomial.eval v (lift (q j))) y (velocity (E.C.C i) (coord i) b Z) ≠ 0 := by
  let y := state (coord i) (E.C.C i (coord i))
  constructor
  · exact integer_obstruction E.C E.sites (E.regular none) (E.arithmetic none) E.adapted
  rintro ⟨q,hq,ht⟩
  by_contra hn
  have he : ∃ δ : ArithmeticDerivation, δ (coord i) ≠ 0 := by
    by_contra! he
    exact hi (ArithmeticDerivation.detects he)
  obtain ⟨δ,hd⟩ := he
  let Z := E.raw δ i (coord i)
  obtain ⟨j,hj⟩ := ht _ hd Z ((E.not_special_iff_normalizes hd).mp hn)
  have hv : velocity (E.C.C i) (coord i) (δ (coord i)) Z ∈ Specialization.relationTangent y :=
    (velocity_iff (E.sample δ i).self_of_nhds.det (δ (coord i)) Z).mpr ⟨δ,rfl,rfl⟩
  exact hj ((Specialization.mem_relationTangent _ _).mp hv _ (algebraic_lift _) ((eval_lift _ _).trans (hq j)))

end
end ZilberPink.Fuchsian.SpinSquare.Permuted.ArithFrame
