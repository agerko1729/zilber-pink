import ZilberPink.IntegralCentersLocal

/-!
# From persistence of a marking on the ordered poles to an open set of realizable markings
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
theorem Envelope.interior_of_localMarks {c : (D.F.sheets (Mat r)).Total} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {W : Variation (AffineLine.model (D.F.X c.proj).P) r} (hW : D.F.represents c 0 a Q W)
    (hf : W.FullMonodromyLie (AffineLine.smooth _) (ClosedFamily.mark (D.F.X c.proj).w))
    (hs : Specialization.Specializes (D.poleTuple c.proj) (D.poleTuple D.b))
    (hm : LocalMarks (D.poleTuple c.proj)) :
    c ∈ interior (D.F.possible 0 a Q) := by
  obtain ⟨S,hS,hg,h⟩ := hm _ (D.poleTuple_image _) _ W _ (D.arithmeticMark hw _) hW.1 hf
  apply mem_interior_iff_mem_nhds.mpr
  have hh := (D.F.sheets (Mat r)).covering.continuous.continuousAt (x:=c)
  filter_upwards [hh.eventually (D.continuous_poleTuple.continuousAt.eventually h),
    D.F.near_possible_iff D.stationary hS hg hW] with z hz he
  apply he.mpr
  rw [← D.poleTuple_image z.proj]
  exact hz fun p hp => D.poles_specialize z.proj p (hs p hp)

include hw in
theorem Envelope.persistent_local (hm : LocalMarks (D.poleTuple D.b)) : VerticalLift.Persistent (E:=E) := by
  refine ⟨D.stationary,D.arithmeticMark hw,Configuration.model_atlas D.ht D.T.smooth.2 D.hj D.hp,?_⟩
  exact D.interior_of_localMarks hw (W:=E.moving.variation)
    ⟨E.moving.weighted.weight,rfl,rfl,fun _ => rfl⟩ E.fullLie (fun _ hp => hp) hm


end TubeModel
end
end ZilberPink.Coordinates
