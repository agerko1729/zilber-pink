import ZilberPink.FrozenOneRank
import ZilberPink.SlopeMonodromyWhole

/-!
# One sampled fiber captures the relevant part of a fixed factor

The possible ideals are finite. Matching the ideal at one
point forces the same rank difference on every irreducible
input containing that point.
-/

namespace ZilberPink.Coordinates.FrozenOne

open Set PairGain WeightedVariation
noncomputable section
variable {B : ModelObj} {w : ℤ} (C W : WeightedVariation B.M w) (z : B.X)

def kernel (x : B.X) : Submodule ℂ (Mat C.r) := restriction (C.freeze z) (W.freeze x) z

def pair (u : B.X) := (W.freeze u).plus W

def triple (u : B.X) := (C.freeze z).plus (pair W u)

def cost (u : B.X) := Filtered.rank (parabolicSpace C.V.label (C.V.H z z)) (kernel C W z u)

theorem kernel_finite : (range (kernel C W z)).Finite :=
  (finite_range_restriction (C.freeze z) z).subset (by rintro _ ⟨x,rfl⟩;exact ⟨W.freeze x,rfl⟩)

theorem point_rank (u x : B.X) :
    (triple C W z u).V.pointOrbitRank x - (pair W u).V.pointOrbitRank x =
      Filtered.rank (parabolicSpace C.V.label (C.V.H z z)) (kernel C W z u ⊓ kernel C W z x) := by
  have he := rank_restriction (C.freeze z) ((W.freeze u).plus W) x
  rw [restriction_plus] at he
  exact he

theorem rank_le (u : B.X) (Y : Subvariety B.X) :
    (triple C W z u).V.data.a Y - (pair W u).V.data.a Y ≤ cost C W z u := by
  obtain ⟨x,hx,he⟩ := ((triple C W z u).V.domain_isGreatest Y).1
  have h := ((pair W u).V.domain_isGreatest Y).2 ⟨x,hx,rfl⟩
  have hh : (triple C W z u).V.pointOrbitRank x - (pair W u).V.pointOrbitRank x ≤ cost C W z u :=
    (point_rank C W z u x).le.trans (Filtered.rank_mono _ inf_le_left)
  omega

theorem triple_pair (u : B.X) : (triple C W z u).V.LocalHodgeRepresentation (pair W u).V :=
  ((C.freeze z).V.directSum_quotient_right (pair W u).V ((C.freeze z).weight.trans (pair W u).weight.symm)).representation

theorem rank_eq {x u : B.X} (he : kernel C W z u ≤ kernel C W z x) {Y : Subvariety B.X} (hx : x ∈ (Y : Set B.X)) :
    (triple C W z u).V.data.a Y - (pair W u).V.data.a Y = cost C W z u := by
  apply le_antisymm (rank_le C W z u Y)
  have h := (triple_pair C W z u).increment B.smooth (show point x ≤ Y from singleton_subset_iff.mpr hx)
  rw [Variation.domain_point,Variation.domain_point,point_rank,inf_eq_left.mpr he] at h
  exact h

theorem triple_representation (hp : C.V.data.p (whole B.X) = 0) (u : B.X) :
    (triple C W z u).V.LocalHodgeRepresentation (W.plus C).V := by
  have hc : (triple C W z u).V.LocalHodgeRepresentation (C.freeze z).V :=
    ((C.freeze z).V.directSum_quotient_left (pair W u).V ((C.freeze z).weight.trans (pair W u).weight.symm)).representation
  have hw : (pair W u).V.LocalHodgeRepresentation W.V :=
    ((W.freeze u).V.directSum_quotient_right W.V ((W.freeze u).weight.trans W.weight.symm)).representation
  exact representation_pair ((triple_pair C W z u).trans hw)
    (hc.trans (C.freeze_quotient_of_period_zero B.smooth hp z).representation)

theorem optimal {Y : Subvariety B.X} {x u : B.X} (hp : C.V.data.p (whole B.X) = 0)
    (he : kernel C W z u ≤ kernel C W z x) (hx : x ∈ (Y : Set B.X)) {A : Set (Subvariety B.X)}
    (h : Y ∈ optima (W.plus C).V.data.e A) : Y ∈ optima (pair W u).V.data.e A := by
  have ht := (triple_representation C W z hp u).optima_subset B.smooth A h
  refine ⟨h.1,fun Z hz hyz => ?_⟩
  have hh := ht.2 Z hz hyz
  have h₁ := rank_eq C W z he hx
  have h₂ := rank_eq C W z he (hyz.le hx)
  rw [Variation.source_defect_sdim,Variation.source_defect_sdim] at hh ⊢
  omega

end
end ZilberPink.Coordinates.FrozenOne
