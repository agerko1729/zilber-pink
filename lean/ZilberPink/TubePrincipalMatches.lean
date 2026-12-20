import ZilberPink.TubePrincipalRoots
import ZilberPink.MatchingOneConclusion

/-!
# One full match on each punctured plane suffices for the complex point test
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace AffinePrincipal

open PrimeChart MvPolynomial
variable (p : Pol 1) (hp : p ≠ 0)

theorem regular_unpunctured : (AffineLine.model (punctureSet p)).RegularInCharts (model p) (unpunctured p hp) := by
  refine fun t => ⟨univ,0,0,X,fun _ => 1,isOpen_univ,mem_univ _,fun u _ =>
    ⟨by simp,nonzero _ _,fun i => ?_⟩⟩
  simp only [map_one,ne_eq,one_ne_zero,not_false_eq_true,div_one,true_and,eval_X]
  rw [unpunctured,chart_into,AffineLine.chart_zero]
  fin_cases i <;> rfl

theorem full_match_of_plane
    (h : ∀ (W : WeightedVariation (ClosedFamily.plane (punctureSet p)).M 0) (z : AffineLine.Space (punctureSet p)),
      W.V.FullMonodromyLie (AffineLine.smooth _) z →
        (W.arithmeticFullMatches (A := ClosedFamily.plane _)).Nonempty)
    (V : WeightedVariation (obj p hp).M 0) (z : (obj p hp).X)
    (hv : V.V.FullMonodromyLie (obj p hp).smooth z) :
    (V.arithmeticFullMatches (A := obj p hp)).Nonempty := by
  let A := ClosedFamily.plane (punctureSet p)
  let B := obj p hp
  let f : A.X → B.X := unpunctured p hp
  have hf : A.M.RegularInCharts B.M f := regular_unpunctured p hp
  have hg : DenseRange f := (surjective_unpunctured p hp).denseRange
  let W := WeightedVariation.pullback hf V
  let x := Classical.arbitrary A.X
  have hx : W.V.FullMonodromyLie A.smooth x :=
    (V.V.pullback_fullMonodromyLie_iff_of_dense hf hg x).mpr (hv.at_point _)
  obtain ⟨u,hu⟩ := h W x hx
  exact ⟨f u,hu⟩

end AffinePrincipal
end
end ZilberPink.Coordinates
