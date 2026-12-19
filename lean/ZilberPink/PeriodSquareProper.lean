import ZilberPink.PeriodSquareCover
import ZilberPink.PeriodSquareCount
import ZilberPink.CorrespondenceRankMarked

/-!
# A rational period correspondence lies in a proper special subvariety
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates AffineLine

namespace PeriodSquare

open MvPolynomial
namespace Graph

variable (G : Graph)

def Rational : Prop :=
  ∃ e : RationalChange 2, ∀ᶠ t in 𝓝 0,
    Matches e.l ((Patch.pick G.x).value (G.x+t)) ((Patch.pick (G.y 0)).value (G.y t))

theorem corresponds (hr : G.Rational) : Corresponds G.x G.y := by
  obtain ⟨e,he⟩ := hr
  exact ⟨e.l,Matrix.det_ne_zero_of_right_inverse e.lv,he⟩

theorem drops (hr : G.Rational) : ∀ᶠ t in 𝓝 0, pair.pointOrbitRank (G.pt t) ≤ 1 := by
  obtain ⟨e,he⟩ := hr
  have h₁ : Tendsto (fun t : ℂ => G.x+t) (𝓝 0) (𝓝 G.x) := by
    simpa using ((continuous_const.add continuous_id : Continuous (fun t : ℂ => G.x+t)).tendsto 0)
  have hA := (Patch.pick G.x).isOpen.mem_nhds (A.charts.covers G.center)
  have hB := (Patch.pick (G.y 0)).isOpen.mem_nhds (B.charts.covers G.center)
  filter_upwards [he,G.near_pt,h₁.eventually hA,G.analytic.continuousAt.eventually hB] with t he hm ha hb
  rw [← hm.1] at ha he
  rw [← hm.2] at hb he
  exact Matches.pointRank_le (A := A.charts) (B := B.charts) (i := G.center) (j := G.center) ha hb he

theorem proper (hr : G.Rational) : ∃ Z ∈ smallSpecial, G.hull ⊆ Z := by
  letI : Countable smallSpecial := countable_smallSpecial.to_subtype
  have h : ∀ᶠ t in 𝓝 0, ∃ Z : smallSpecial, G.pt t ∈ (Z.1 : Set Plane) :=
    (G.drops hr).mono fun t ht => let ⟨Z,hz,he⟩ := rank_drop ht; ⟨⟨Z,hz⟩,he⟩
  obtain ⟨Z,hZ⟩ := G.covered (fun Z : smallSpecial => (Z.1 : Set Plane)) (fun Z => Z.1.isClosed) h
  exact ⟨Z.1,Z.2,hZ⟩

theorem exists_polynomial (hr : G.Rational) : ∃ q : Poly, q ≠ 0 ∧ G.Vanishes q := by
  obtain ⟨Z,⟨_,hn⟩,hz⟩ := G.proper hr
  have hp : ¬ univ ⊆ (Z : Set Plane) := fun h => hn (le_antisymm (le_whole Z) h)
  obtain ⟨z,_,he⟩ := not_subset.mp hp
  obtain ⟨q,hq,he⟩ := separate Z.isClosed he
  refine ⟨q,fun h => he (by simp [zeros,h]),?_⟩
  filter_upwards [G.coord_pt,G.lands] with t ht hm
  rw [← ht]
  exact hq (hz hm)

end Graph

end PeriodSquare
end
end ZilberPink.Legendre
