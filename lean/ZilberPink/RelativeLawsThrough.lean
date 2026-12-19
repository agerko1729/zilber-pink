import ZilberPink.RelativeLaws
import ZilberPink.RectangleGap

/-!
# Relative laws on either side of a triangle satisfy both oriented comparisons
-/

namespace ZilberPink.Transport

open Function Set Filter
open scoped Topology
noncomputable section

namespace RelativeLaws
variable {X : Type*} [PseudoMetricSpace X] (P : RelativeLaws X)

theorem absolute_symm (a b : X) (s : ℝ) : (P.law a b).firstAbove s = (P.law b a).firstAbove s := by
  rw [Law.firstAbove,Law.firstAbove,P.reverse,P.reverse,add_comm]

theorem through_left (a b c : X) : Law.Through (P.law a c) (P.law b c) (P.law a b) := by
  constructor
  · intro s t hs ht
    rw [add_comm s t,add_comm ((P.law b c).firstAbove s)]
    exact P.split a b c t s ht hs
  intro s t hs ht
  rw [add_comm s t,add_comm ((P.law a c).firstAbove s),P.absolute_symm a b]
  exact P.split b a c t s ht hs

theorem through_right (a b c : X) : Law.Through (P.law c b) (P.law c a) (P.law a b) := by
  constructor
  · exact P.split c a b
  intro s t hs ht
  rw [P.absolute_symm a b]
  exact P.split c b a s t hs ht

end RelativeLaws

end
end ZilberPink.Transport
