import ZilberPink.IntegralCentersInterior
import ZilberPink.IntegralCentersProjection

/-!
# Separated ordered punctures carrying the same moving monodromy approach the marked fiber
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

variable {S : Set (D.F.Loop D.b)} (hs : S.Finite) (hg : Generates S)

include hw hs hg in
theorem Envelope.approach_separated_mark (hi : AlgebraicIsolatedPoles) (h₃ : ThreePointConnections) :
    ∃ᶠ b in 𝓝 D.b, Carries E.moving.variation (D.F.X D.b).w S (D.F.X b).P ∧
      Separation.SeparatedOn (parameterClosure (D.poleTuple D.b)) (D.poleTuple b) := by
  let u := D.T.M.chart D.j (D.T.M.value D.b)
  have he := separated_poles_on_marked hi h₃ E.moving.variation (D.arithmeticMark hw _) hs hg
    isOpen_univ (mem_univ u) (D.hp (D.T.M.value D.b))
  intro hn
  obtain ⟨W,hW,h₁⟩ := ((D.T.M.eventually_point_iff (D.T.M.value D.b) _).mp hn).in_chart (D.hj _)
  have hl := D.ht.eventually_chart_of_specializes D.T.M.definedOverAlgebraics_univ (mem_univ (D.T.M.value D.b)) (D.hj _)
  obtain ⟨b,⟨ha,hb⟩,hm,hy⟩ := (he.and_eventually (inter_mem hW hl)).exists
  obtain ⟨t,_,ht,rfl⟩ := hy (mem_parameterClosure.mp ha.2.1)
  exact h₁ t ht hm ⟨(D.hp t) ▸ ha.2.2,hb⟩

theorem Envelope.aligned_full {c : (D.F.sheets (Mat E.s)).Total}
    {W : Variation (AffineLine.model (D.F.X c.proj).P) E.s}
    (hW : D.F.represents c 0 E.moving.variation.label (VerticalLift.form (E:=E)) W)
    {e : Change (D.F.X D.b) (D.F.X c.proj)}
    (he : D.F.aligned (D.F.hodgeSheet D.b E.moving.variation) c S e) :
    W.FullMonodromyLie (AffineLine.smooth _) (ClosedFamily.mark (D.F.X c.proj).w) := by
  apply E.fullMonodromyLie_of_loops (AffineLine.smooth _) _ hW.1 ⊤
  intro a _
  obtain ⟨g,rfl⟩ := ClosedFamily.onto_classical a
  refine ⟨ClosedFamily.onClassical (D.F.X c.proj).w (e.loops g),?_⟩
  rw [Variation.loopChange_left (A := ClosedFamily.plane _) W,Variation.loopChange_left (A := ClosedFamily.plane _) E.moving.variation]
  exact (hW.2.2.2 _).trans (he.1 g)


end TubeModel
end
end ZilberPink.Coordinates
