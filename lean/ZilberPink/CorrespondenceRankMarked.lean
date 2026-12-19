import ZilberPink.CorrespondenceRankOrbit

/-!
# Pointwise rank from elliptic periods in two arbitrary markings
-/

namespace ZilberPink.Legendre.Matches

open Coordinates
noncomputable section

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}
    {x i j : X} {A B : UpperCharts M} {e : RationalChange 2}

theorem marked_orbit_eq (hi : x ∈ A.patch i) (hj : x ∈ B.patch j)
    (he : Matches e.l (A.value i x) (B.value j x)) :
    (A.variation.directSum B.variation rfl).pointOrbitRank x = A.variation.pointOrbitRank x := by
  let u := A.variation.transition hi (A.covers x)
  let v := B.variation.transition (B.covers x) hj
  have h₁ : Matches u.l (A.value x x) (A.value i x) := A.mobius i x x hi (A.covers x)
  have h₂ : Matches v.l (B.value j x) (B.value x x) := B.mobius x j x (B.covers x) hj
  have h : Matches ((v.comp e).comp u).l (A.value x x) (B.value x x) := (h₂.compose he).compose h₁
  exact h.orbit_eq

theorem pointRank_le [IrreducibleSpace X] (hi : x ∈ A.patch i) (hj : x ∈ B.patch j)
    (he : Matches e.l (A.value i x) (B.value j x)) :
    (A.variation.directSum B.variation rfl).pointOrbitRank x ≤ 1 := by
  rw [he.marked_orbit_eq hi hj]
  exact ((A.variation.domain_isGreatest (whole X)).2 ⟨x,Set.mem_univ _,rfl⟩).trans
    (A.variation.domain_le_one_low_rank (by decide) _)

end
end ZilberPink.Legendre.Matches
