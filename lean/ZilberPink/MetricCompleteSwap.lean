import ZilberPink.VolumeLawsComplete
import ZilberPink.RelativeLaws
import ZilberPink.RectangleGap
import ZilberPink.MetricVolumeSwap

/-!
# The swap in a pointed ultralimit of completed spaces with distance laws
-/

/-!
## Relative laws on either side of a triangle satisfy both oriented comparisons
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

/-! ## Passing the swap to the limit -/

namespace ZilberPink.Transport

open Function Set Filter
open scoped Topology
noncomputable section

namespace MetricFamily
open Trace.Rectangle
variable {I : Type} (S : MetricFamily I)

variable (V : ∀ i, RelativeLaws (S.X i))

def data (a b : S.Point) (i : I) := (V i).law (a.val i) (b.val i)

theorem data_limit (a b : S.Point) :
    Tendsto (fun i => (S.data V a b i).second) S.l (𝓝 (dist a b ^ 2)) := by
  simpa only [data,RelativeLaws.second] using (S.limit a b).pow 2

theorem complete_swap (hm : ∀ i, HasMidpoints (S.X i))
    (U : S.Point → S.Point) (hi : Isometry U) (b e p : S.Point)
    (he : SmallTails S.l (S.data V b (U e))) (htb : SmallTails S.l (S.data V b (U b)))
    (hb : Tendsto (fun i => (S.data V b (U b) i).firstAbove 0) S.l (𝓝 0))
    (hp : Tendsto (fun i => (S.data V p (U p) i).firstAbove 0) S.l (𝓝 0))
    (hbpe : dist b p ^ 2 = dist b e ^ 2 + dist p e ^ 2)
    (heu : 2 * dist b e ^ 2 ≤ dist e (U e) ^ 2) :
    dist b (U e) = dist b e ∧ dist p (U e) = dist p e ∧ dist b e ≤ dist p e ∧
      (dist b e = dist p e → dist e (U e)^2 = 2 * dist b e ^ 2) := by
  refine swap_of_laws (S.data V) U b e p (S.hasMidpoints_of_mids hm) hi
    (S.data_limit V) he htb hb hp ?_ hbpe heu
  refine Eventually.of_forall fun i => ?_
  exact ⟨(V i).through_left _ _ _,(V i).through_left _ _ _,(V i).through_right _ _ _,
    (V i).through_right _ _ _⟩

end MetricFamily

end
end ZilberPink.Transport
