import ZilberPink.IntegralCentersInterior
import ZilberPink.HodgePatchesPropagation

/-!
# In transcendence degree one failure requires an isolated nonarithmetic configuration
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

theorem localMarks_of_algebraic {u : Vec k} (ha : ∀ i, IsAlgebraic ℚ (u i)) : LocalMarks u := by
  rintro P hp r V x _ _ _
  obtain ⟨S,hs,hg⟩ := exists_generating_loops P x
  refine ⟨S,hs,hg,Eventually.of_forall fun v hv => ?_⟩
  have he : v = u := funext fun i => specializes_fixed_entry hv i (ha i)
  rw [he]
  exact (marked_center (V:=V) hg (s:=id) (mem_univ u) hp).2.2

theorem localMarks_of_rank {u : Vec k} (hr : RankBound (Finset.univ.image u) 1)
    (ha : Finset.univ.image u ∈ isolatedConfigurations → ∀ i, IsAlgebraic ℚ (u i)) : LocalMarks u := by
  by_cases hi : Finset.univ.image u ∈ isolatedConfigurations
  · exact localMarks_of_algebraic (ha hi)
  obtain ⟨l,⟨A⟩⟩ := Specialization.exists_chart u
  apply localMarks_of_curve u hi A
  by_contra! hd
  let j : Fin 2 ↪ Fin l := Fin.castLEEmb hd
  exact hr _ (fun i => Finset.mem_image_of_mem u (Finset.mem_univ (A.idx (j i)))) ((independent_chart A).comp j j.injective)

theorem Envelope.realization_of_persistent
    (h : ∀ (V : Variation (AffineLine.model (D.F.X D.b).P) r)
      (E : V.MonodromySplit (AffineLine.smooth _) (ClosedFamily.mark (D.F.X D.b).w)), VerticalLift.Persistent (E:=E))
    (U : Variation (AffineLine.model P) r) : Nonempty (U.MovingLoopRealization (AffineLine.smooth P)) := by
  have ht (V : Variation (AffineLine.model (D.F.X D.b).P) r) :
      Nonempty (V.MovingLoopRealization (AffineLine.smooth _)) := by
    obtain ⟨E⟩ := V.exists_monodromySplit_smooth (AffineLine.smooth _) (ClosedFamily.mark (D.F.X D.b).w)
    exact ⟨((h V E).realization D.presents D.hj D.hp).choose⟩
  rw [D.center] at ht
  exact ht U

theorem realization_rank_one (hr : RankBound P 1)
    (ha : P ∈ isolatedConfigurations → ∀ z ∈ P, IsAlgebraic ℚ z)
    (U : Variation (AffineLine.model P) r) : Nonempty (U.MovingLoopRealization (AffineLine.smooth P)) := by
  obtain ⟨w,hw,⟨D⟩⟩ := envelope_nonempty P
  have he := (D.poleTuple_image D.b).trans D.center
  have hm : LocalMarks (D.poleTuple D.b) := by
    apply localMarks_of_rank (he.symm ▸ hr)
    intro hi i
    apply ha (he ▸ hi)
    exact he.le (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  exact D.realization_of_persistent (fun _ E => D.persistent_local hw E hm) U


end TubeModel
end
end ZilberPink.Coordinates
