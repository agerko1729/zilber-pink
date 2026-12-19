import ZilberPink.AABLine
import ZilberPink.ZTPunctured

/-!
# Finite generation for polynomial complements

No smoothness or squarefreeness of the deleted
hypersurface is required.
-/

namespace ZilberPink.PathCover

theorem finite_alphabet_polynomial {n : ℕ} (p : MvPolynomial (Fin n) ℂ)
    (w : {x : Fin n → ℂ // MvPolynomial.eval x p ≠ 0}) :
    ∃ S : Set (FundamentalGroup _ w), S.Finite ∧ Submonoid.closure S = ⊤ := by
  cases n with
  | zero => exact finite_alphabet_subsingleton w
  | succ n =>
    obtain ⟨P,z,φ,hφ⟩ := surjective_of_polynomial p w
    exact finite_alphabet_of_surjective φ hφ (Coordinates.AffineLine.finite_alphabet P z)

end ZilberPink.PathCover
