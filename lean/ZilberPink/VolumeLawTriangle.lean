import ZilberPink.VolumeLawSquare
import ZilberPink.RelativeUnique
import ZilberPink.RectangleGap

/-!
# Uniqueness and all triangle comparisons for the bounded relative laws
-/

namespace ZilberPink.Transport

open Function Set Filter
open scoped Topology
noncomputable section

namespace Volume

variable {X : Type*} [Lattice X] (V : Volume X)

theorem eq_law {P : Law} {a b : X} (he : ∀ s, P.test false s = V.gain a (V.sh (-s) b)) :
    P = V.law a b := by
  refine Law.ext_test fun s => ?_
  rw [he,V.test]
  simpa only [zero_add,V.zero] using (V.F_join a b 0 s).symm

theorem absolute_symm (a b : X) (s : ℝ) : (V.law a b).firstAbove s = (V.law b a).firstAbove s := by
  rw [V.firstAbove,V.firstAbove,add_comm]

theorem triangle (a b c : X) (s t : ℝ) :
    (V.law a c).firstAbove (s+t) ≤ (V.law a b).firstAbove s + (V.law b c).firstAbove t := by
  have h := V.F_triangle c b a t s
  rw [add_comm t s] at h
  rw [V.firstAbove,V.firstAbove,V.firstAbove]
  linarith only [V.F_triangle a b c s t,h]

theorem through_left (a b c : X) : Law.Through (V.law a c) (V.law b c) (V.law a b) := by
  constructor
  · intro s t _ _
    rw [add_comm s t,add_comm ((V.law b c).firstAbove s)]
    exact V.triangle a b c t s
  intro s t _ _
  rw [add_comm s t,add_comm ((V.law a c).firstAbove s),V.absolute_symm a b]
  exact V.triangle b a c t s

theorem through_right (a b c : X) : Law.Through (V.law c b) (V.law c a) (V.law a b) := by
  constructor
  · exact fun s t _ _ => V.triangle c a b s t
  intro s t _ _
  rw [V.absolute_symm a b]
  exact V.triangle c b a s t

end Volume

end
end ZilberPink.Transport
