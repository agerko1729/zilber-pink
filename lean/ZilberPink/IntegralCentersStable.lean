import ZilberPink.IntegralCentersCurve
import ZilberPink.IntegralCentersLiftMark
import ZilberPink.HodgePatchesLifting

/-!
# A persistence criterion tested only at separated configurations of transcendence degree at least two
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

/-- Openness of realizable markings remains unproved at arbitrary
separated configurations. Separation is relative to the relations
among the ordered punctures alone. -/
def SeparatedMarks : Prop :=
  ∀ (k : ℕ) (u : Vec k), Injective u → ¬ RankBound (Finset.univ.image u) 1 →
    Separation.SeparatedOn (parameterClosure u) u → LocalMarks u

theorem SeparatedMarks.localMarks (hm : SeparatedMarks) (hi : AlgebraicIsolatedPoles)
    {u v : Vec k} (hv : Injective v) (he : Separation.SeparatedOn (parameterClosure u) v) : LocalMarks v := by
  by_cases hr : RankBound (Finset.univ.image v) 1
  · exact localMarks_of_rank hr (fun ha i => hi _ ha _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  apply hm _ _ hv hr
  apply separated_on_subset (A:=parameterClosure v) he (fun _ _ h => h)
  exact fun _ hh p hp hu => hh p hp (he.1 p hp hu)

include hw in
theorem Envelope.persistent_of_separated (hi : AlgebraicIsolatedPoles) (h₃ : ThreePointConnections)
    (hm : SeparatedMarks) : VerticalLift.Persistent (E:=E) := by
  have hA : D.F.regularPoles := Configuration.model_atlas D.ht D.T.smooth.2 D.hj D.hp
  refine ⟨D.stationary,D.arithmeticMark hw,hA,?_⟩
  let F := D.F
  let b := F.hodgeSheet D.b E.moving.variation
  let a := E.moving.variation.label
  let Q := VerticalLift.form (E:=E)
  have hv : F.represents b 0 a Q E.moving.variation :=
    ⟨E.moving.weighted.weight,rfl,rfl,fun _ => rfl⟩
  have hc : IsClosed (interior (F.possible 0 a Q)) := (F.interior_possible D.stationary (D.arithmeticMark hw) hA).1
  apply hc.closure_subset
  apply mem_closure_iff_nhds.mpr
  intro U hU
  obtain ⟨S,hs,hg⟩ := exists_generating_loops _ (F.X D.b).w
  have he := D.approach_separated_mark hw E hs hg hi h₃
  have hu := (F.sheets (Mat E.s)).covering.isOpenMap.image_mem_nhds (inter_mem hU (F.near_aligned (b:=b) D.stationary hs))
  obtain ⟨t,⟨hr,ht⟩,c,⟨h₁,e,h₂⟩,rfl⟩ := (he.and_eventually hu).exists
  obtain ⟨W,hW⟩ := (F.possible_iff_carries D.stationary hg h₂ hv).mpr hr
  have hd := ht.specializes (show D.poleTuple D.b ∈ parameterClosure (D.poleTuple D.b) from fun _ _ hp => hp)
  exact ⟨c,h₁,D.interior_of_localMarks hw hW (D.aligned_full E hW h₂) hd
    (hm.localMarks hi (D.poleTuple_injective c.proj) ht)⟩


end TubeModel
end
end ZilberPink.Coordinates
