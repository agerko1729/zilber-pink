import ZilberPink.AnalyticCone

/-!
# Projections and homogeneous hypersurfaces of cones
-/

namespace ZilberPink.Coordinates.Cone

/-- Project along the last coordinate in the specified linear coordinates. -/
def projection {d : ℕ} (e : (Vec d × ℂ) ≃L[ℂ] Vec (d + 1)) (S : Set (Vec (d + 1))) :
    Set (Vec d) := {x | ∃ z, e (x, z) ∈ S}

/-- Containment of the zeros of a polynomial scaling with positive degree.
For a proper cone the containment forces the polynomial to be nonzero. -/
def ContainsHypersurface {n : ℕ} (S : Set (Vec n)) : Prop :=
  ∃ (p : MvPolynomial (Fin n) ℂ) (N : ℕ), 0 < N ∧
    (∀ y (a : ℂ), a ≠ 0 → MvPolynomial.eval (a • y) p = a ^ N * MvPolynomial.eval y p) ∧
    {y | MvPolynomial.eval y p = 0} ⊆ S

end ZilberPink.Coordinates.Cone
