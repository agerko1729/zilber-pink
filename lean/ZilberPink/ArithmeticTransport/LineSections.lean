import ZilberPink.ArithmeticTransport.PrincipalLevel
import ZilberPink.BelyiArithmetic
import ZilberPink.TernaryRigidity.Orbits

/-!
# Arithmetic realization on a punctured line in small dimension

The identity projection realizes a line with algebraic punctures as
a covering curve. Rank at most three or monodromy Lie dimension at
most five suffices for the arithmetic extension at an algebraic mark.
-/

namespace ZilberPink.Coordinates.AffineLine

open RiemannCover CurveAction Fuchsian.SpinSquare
noncomputable section

variable {P : Finset ℂ} {y : Space P} {r : ℕ}
    (hP : ∀ t ∈ P, IsAlgebraic ℚ t) (hy : IsAlgebraic ℚ (planePoint y).val)
    {V : Variation (model P) r} (D : V.MonodromySplit (smooth P) y)

/-- The identity polynomial puts the line itself in the covering-curve setting. -/
def identityCover (P : Finset ℂ) : PolynomialCover P P where
  poly := Polynomial.X
  pass := Belyi.identity (fun _ h => h)
  punctures := by ext t; simp [Belyi.value]

theorem identity_projection (t : Space P) : (identityCover P).projection.f t = t := by
  apply coord_injective
  change Polynomial.aeval (coord t) Polynomial.X = coord t
  exact Polynomial.aeval_X _

include hy in
theorem integral_line_curve (hr : r ≤ 3 ∨ V.monodromyDimension y ≤ 5) :
    let G := (identityCover P).projection
    let h := (identityCover P).arithmetic hP
    ∃ (ha : (model P).AlgebraicPoint y) (S : IntegralExtension (h.galoisAction ha) (D.moving.variation.dyadicPi y)),
      S.curveMark ha = S.curveGround ∧ ∀ x (hx : (model P).AlgebraicPoint x), G.MarkedPair x y (S.curveMark hx) := by
  let h := (identityCover P).arithmetic hP
  have ha : (model P).AlgebraicPoint y := (h.algebraicPoint_iff y).mpr (by rw [identity_projection]; exact hy)
  have ht := h.finiteTrace_small ha V hr
  exact ⟨ha, (h.finiteTrace_iff_integral ha D).mp ht⟩

end
end ZilberPink.Coordinates.AffineLine
