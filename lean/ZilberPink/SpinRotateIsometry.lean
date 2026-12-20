import ZilberPink.SpinLiftChange

/-! Isometries of a rational ternary form and their fixed lines on a parameterized conic. -/

namespace ZilberPink.Fuchsian.SpinSquare

open Matrix Coordinates Set Function Filter
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

def Isom (Q : Square 3 ℚ) (R : RationalChange 3) : Prop :=
  ∀ v u, pairing Q (R.l.mulVec v) (R.l.mulVec u) = pairing Q v u

theorem Isom.mul {Q : Square 3 ℚ} {R S : RationalChange 3} (hR : Isom Q R) (hS : Isom Q S) :
    Isom Q (R * S) := by
  intro v u
  change pairing Q ((R.l * S.l).mulVec v) ((R.l * S.l).mulVec u) = _
  rw [← mulVec_mulVec, ← mulVec_mulVec, hR, hS]

def Fix (v : ℂ → Vec 3) (U : Set ℂ) (g : RationalChange 3) : Prop :=
  ∃ t ∈ U, ∃ c : ℂ, g.l.mulVec (v t) = c • v t

end
end ZilberPink.Fuchsian.SpinSquare
