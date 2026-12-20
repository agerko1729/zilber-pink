import ZilberPink.IntegralCentersCurve
import ZilberPink.PunctureAlignConclusion

/-!
# One variation and its moving adjoint suffice for an arithmetic realization
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open Energy.Characters AffineLine TubeModel

open Fuchsian.Infinitesimal.Equations Fuchsian.Infinitesimal.Equations.Filtered.Exceptional
open LowerDimension
namespace TubeModel

variable {k n l q d : ℕ} {P : Finset ℂ} {w : ℂ} (D : Envelope P w)

open PathCover Fuchsian Fuchsian.Infinitesimal Equations.Filtered

open Family
variable (hw : IsAlgebraic ℚ w) {r : ℕ} {V : Variation (AffineLine.model (D.F.X D.b).P) r}
    (E : V.MonodromySplit (AffineLine.smooth _) (ClosedFamily.mark (D.F.X D.b).w))

include hw in
theorem Envelope.persistent_of_motion (h : MotionAligns E.moving.variation (D.F.X D.b).w) :
    VerticalLift.Persistent (E:=E) := by
  obtain ⟨S,hs,hg⟩ := exists_generating_loops _ (D.F.X D.b).w
  have hp := h.persistent (D.arithmeticMark hw _) hs hg (D.poleTuple_injective D.b) (D.poleTuple_image D.b)
  let c := D.F.hodgeSheet D.b E.moving.variation
  have hc : D.F.represents c 0 E.moving.variation.label (VerticalLift.form (E:=E)) E.moving.variation :=
    ⟨E.moving.weighted.weight,rfl,rfl,fun _ => rfl⟩
  refine ⟨D.stationary,D.arithmeticMark hw,Configuration.model_atlas D.ht D.T.smooth.2 D.hj D.hp,?_⟩
  apply mem_interior_iff_mem_nhds.mpr
  have hh := (D.F.sheets (Mat E.s)).covering.continuous.continuousAt (x:=c)
  filter_upwards [hh.eventually (D.continuous_poleTuple.continuousAt.eventually hp),
    D.F.near_possible_iff D.stationary hs hg hc] with z hz he
  apply he.mpr
  rw [← D.poleTuple_image z.proj]
  exact hz (D.poles_specialize z.proj)

private theorem eq_plane (X : Plane) (x : punctured P) (hp : X.P = P) (he : X.w.val = x.val) :
    X = ⟨P,x⟩ := by
  obtain ⟨Q,y⟩ := X
  change Q = P at hp
  subst Q
  exact congrArg (Plane.mk P) (Subtype.ext he)

theorem realization_of_motion {x : punctured P} (hx : IsAlgebraic ℚ x.val)
    {U : Variation (AffineLine.model P) r} (E : U.MonodromySplit (AffineLine.smooth _) (ClosedFamily.mark x))
    (h : MotionAligns E.moving.variation x) : Nonempty (U.MovingLoopRealization (AffineLine.smooth P)) := by
  obtain ⟨A⟩ := exists_envelope P hx x.property
  let H := fun X : Plane => ∀ (W : Variation (AffineLine.model X.P) r)
    (B : W.MonodromySplit (AffineLine.smooth X.P) (ClosedFamily.mark X.w)),
      MotionAligns B.moving.variation X.w → Nonempty (W.MovingLoopRealization (AffineLine.smooth X.P))
  have ht : H (A.F.X A.b) := by
    intro W B hB
    exact ⟨((A.persistent_of_motion hx B hB).realization A.presents A.hj A.hp).choose⟩
  rw [eq_plane _ x A.center (A.mark A.b)] at ht
  exact ht U E h


end TubeModel
end
end ZilberPink.Coordinates
