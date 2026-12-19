import ZilberPink.MetricVolumeFamily
import ZilberPink.MetricFamilyAction
import ZilberPink.RectangleSwap

/-!
# ADC swap for the pointed ultralimit of bounded shifted lattices
-/

namespace ZilberPink.Transport

open Function Set Filter
open scoped Topology
noncomputable section

namespace MetricFamily
open Trace.Rectangle
variable {I : Type} (S : MetricFamily I)

variable [∀ i, Lattice (S.X i)] (V : ∀ i, Volume (S.X i))
  (hd : ∀ i (a b : S.X i), dist a b^2 = (V i).E a b)

include hd

theorem volume_swap {r : I → ℝ} (hr : ∀ i, 0 < r i) (ht : Tendsto r S.l (𝓝 0))
    (U : S.Point → S.Point) (hi : Isometry U) (b e p : S.Point)
    (he : SmallTails S.l (S.laws V b (U e))) (htb : SmallTails S.l (S.laws V b (U b)))
    (hb : Tendsto (fun i => (S.laws V b (U b) i).firstAbove 0) S.l (𝓝 0))
    (hp : Tendsto (fun i => (S.laws V p (U p) i).firstAbove 0) S.l (𝓝 0))
    (hbpe : dist b p ^ 2 = dist b e ^ 2 + dist p e ^ 2)
    (heu : 2 * dist b e ^ 2 ≤ dist e (U e) ^ 2) :
    dist b (U e) = dist b e ∧ dist p (U e) = dist p e ∧ dist b e ≤ dist p e ∧
      (dist b e = dist p e → dist e (U e)^2 = 2 * dist b e ^ 2) := by
  refine swap_of_laws (S.laws V) U b e p (S.volume_midpoints V hd hr ht) hi
    (S.limits V hd) he htb hb hp ?_ hbpe heu
  refine Eventually.of_forall fun i => ?_
  exact ⟨(V i).through_left _ _ _,(V i).through_left _ _ _,(V i).through_right _ _ _,
    (V i).through_right _ _ _⟩

end MetricFamily

end
end ZilberPink.Transport
