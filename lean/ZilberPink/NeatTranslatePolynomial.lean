import ZilberPink.NeatMarkerLambda
import ZilberPink.TranslatedInverse

/-!
# Clearing the divided difference for translated level-four parameters
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

namespace NeatMarker

section
variable {R : Type} [CommRing R]

def num (x : R) := 4*x^2
def den (x : R) := (1+x^2)^2
def extra (x y : R) := (x+y)*(1-x^2*y^2)

def factorOff (a b c d : R) :=
  (c*b-(b-a)*d) * ((b-a)*c+a*d) * ((b-a)*c-b*d) * (a*c-(a-b)*d) * (a*c-b*d)

def obstruction (x y : R) := extra x y * factorOff (num x) (den x) (num y) (den y)
end

theorem off_formula (a b c d : ℂ) (hb : b ≠ 0) (hd : d ≠ 0) :
    Translates.off (a/b) (c/d) = factorOff a b c d / (b*d)^5 := by
  unfold Translates.off factorOff
  field_simp

theorem difference {x y : ℂ} (hx : lam x ≠ 0) (hy : lam y ≠ 0) :
    lam y - lam x = 4*(y-x)*extra x y / (den x * den y) := by
  have h := denominator_ne hx
  have k := denominator_ne hy
  unfold lam extra den
  field_simp
  ring

def translates (x y : ℂ) : Polynomial ℂ := obstruction (Polynomial.C x + Polynomial.X) (Polynomial.C y + Polynomial.X)

theorem translates_degree (x y : ℂ) : (translates x y).natDegree = 43 := by
  unfold translates obstruction extra factorOff num den
  compute_degree!

end NeatMarker
end
end ZilberPink.Legendre
