import ZilberPink.MetricFamilyMidpoint
import ZilberPink.VolumeCompletion
import ZilberPink.VolumeLawTriangle

/-!
# Relative laws in a limit of lattices measured by normalized volume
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

def laws (a b : S.Point) (i : I) := (V i).law (a.val i) (b.val i)

include hd

theorem limits (a b : S.Point) :
    Tendsto (fun i => (S.laws V a b i).second) S.l (𝓝 (dist a b ^ 2)) := by
  simpa only [hd,laws,Volume.second] using (S.limit a b).pow 2

theorem volume_midpoints {r : I → ℝ} (hr : ∀ i, 0 < r i) (ht : Tendsto r S.l (𝓝 0)) :
    HasMidpoints S.Point :=
  S.hasMidpoints hr ht fun i => (V i).doubleTest (f := id) (hd i)

end MetricFamily

end
end ZilberPink.Transport
