import ZilberPink.VolumeLawsComplete
import ZilberPink.RelativeLawsThrough
import ZilberPink.MetricVolumeSwap

/-!
# The swap in a pointed ultralimit of completed spaces with distance laws
-/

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
