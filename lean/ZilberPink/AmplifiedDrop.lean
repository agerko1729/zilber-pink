import ZilberPink.AmplifiedValue

/-!
# Any movement of an auxiliary scalar forces a large orbit increase
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace AffinePrincipal.Incidence

open PrimeChart MvPolynomial
variable {d n : ℕ}

variable {B T : ModelObj} {f : B.X → T.X} (hf : B.M.RegularInCharts T.M f)
    (W : WeightedVariation T.M 1) {L : List (WeightedVariation B.M 1)}

theorem sum_increment (h : WeightedVariation.pullback hf W ∈ L)
    {x : B.X} {Z : Subvariety B.X} (hx : x ∈ (Z : Set B.X)) :
    W.V.data.a (hf.imageClosure Z) - W.V.pointOrbitRank (f x) ≤
      (WeightedVariation.sum L).V.data.a Z - (WeightedVariation.sum L).V.pointOrbitRank x := by
  have hh := (WeightedVariation.quotient_of_mem h).increment B.smooth
    (show point x ≤ Z from singleton_subset_iff.mpr hx)
  rw [Variation.domain_point,Variation.domain_point] at hh
  change (WeightedVariation.sum L).V.pointOrbitRank x - (W.V.pullback hf).pointOrbitRank x ≤
    (WeightedVariation.sum L).V.data.a Z - (W.V.pullback hf).data.a Z at hh
  rw [W.V.pullback_pointOrbitRank,(W.V.pullback_ranks hf T.smooth _).2] at hh
  omega

namespace Amplifier

variable {w : ℂ} {k : ℕ} (A : Amplifier w k) {g : B.X → A.B.X} (hg : B.M.RegularInCharts A.B.M g)

theorem movement (h : WeightedVariation.pullback hg A.W ∈ L)
    {x : B.X} {Z : Subvariety B.X} (hx : x ∈ (Z : Set B.X)) (hc : g x = A.center)
    (hm : ∃ y ∈ (Z : Set B.X), g y ≠ A.center) :
    (k : ℤ) ≤ (WeightedVariation.sum L).V.data.a Z - (WeightedVariation.sum L).V.pointOrbitRank x := by
  obtain ⟨y,hy,hn⟩ := hm
  have he := A.whole_of_two (hg.imageClosure Z) (x:=g y) (y:=g x)
    (subset_closure ⟨y,hy,rfl⟩) (subset_closure ⟨x,hx,rfl⟩) (hc ▸ hn)
  have hi := sum_increment hg A.W h hx
  rw [he,hc] at hi
  exact A.drop.trans hi

end Amplifier

end AffinePrincipal.Incidence
end
end ZilberPink.Coordinates
