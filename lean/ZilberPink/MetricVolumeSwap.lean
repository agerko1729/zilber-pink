import ZilberPink.MetricFamilyMidpoint
import ZilberPink.VolumeCompletion
import ZilberPink.VolumeLawTriangle
import ZilberPink.MetricFamily
import ZilberPink.RectangleSwap

/-!
# ADC swap for the pointed ultralimit of bounded shifted lattices
-/

/-!
## Relative laws in a limit of lattices measured by normalized volume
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

/-!
## Isometries with bounded displacement of the base act on the ultralimit
-/

namespace ZilberPink.Transport

open Function Set Filter
open scoped Topology
noncomputable section

namespace MetricFamily
open Trace.Rectangle
variable {I : Type} (S : MetricFamily I)

variable (u : ∀ i, S.X i → S.X i) (h : ∀ i, Isometry (u i))
  (hb : ∃ C : ℝ, ∀ᶠ i in (S.l : Filter I), dist (u i (S.base i)) (S.base i) ≤ C)

include h hb in
def move (x : S.Point) : S.Point := ⟨fun i => u i (x.val i),by
  obtain ⟨a,ha⟩ := x.property
  obtain ⟨b,hb'⟩ := hb
  refine ⟨a+b,?_⟩
  filter_upwards [ha,hb'] with i hi hi'
  refine (dist_triangle _ (u i (S.base i)) _).trans ?_
  rw [(h i).dist_eq]
  exact add_le_add hi hi'⟩

theorem isometry_move : Isometry (S.move u h hb) := by
  apply Isometry.of_dist_eq
  intro x y
  refine tendsto_nhds_unique (S.limit _ _) ((S.limit x y).congr' ?_)
  exact Eventually.of_forall fun i => ((h i).dist_eq _ _).symm

end MetricFamily

end
end ZilberPink.Transport

/-! ## Swap in the ultralimit -/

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
