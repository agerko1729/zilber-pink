import ZilberPink.CMGenericDensity
import ZilberPink.EllipticFactorFull
import ZilberPink.FrozenOneComparison
import ZilberPink.MatchElliptic
import ZilberPink.ModularIndices.Strata
import ZilberPink.ModularOrbits.Theorem
import ZilberPink.MovingFieldRank
import ZilberPink.MovingPeriods.Comparison
import ZilberPink.MovingPeriods.Correspondence
import ZilberPink.MovingPeriods.Degree
import ZilberPink.PairGainDense
import ZilberPink.PeriodModelComparison
import ZilberPink.TernaryHeight.MovingTwo
import ZilberPink.TriangleCuspInvariants

/-!
# A stationary factor and a dense set of minimum-rank points

A finite partition by ideals of the stationary Hodge structure
reduces the rank condition to one frozen fiber of the moving system.
For Legendre powers, modular Mordell–Lang gives the dimension bound.
-/

namespace ZilberPink.Coordinates.FrozenOne
open Set WeightedVariation
noncomputable section

variable {B : ModelObj} {w : ℤ} (W C : WeightedVariation B.M w)

/-- On a dense subset, a single frozen fiber detects the same
minimum-rank condition and bounds the generic rank increment. -/
theorem dense_minimum (hc : C.V.data.p (whole B.X) = 0) (T : Subvariety B.X)
    (hd : (T : Set B.X) ⊆ closure {x ∈ (T : Set B.X) |
      (W.plus C).V.pointOrbitRank x ≤ C.V.data.a (whole B.X)}) :
    ∃ u ∈ (T : Set B.X),
      (T : Set B.X) ⊆ closure {x ∈ (T : Set B.X) | (pair W u).V.pointOrbitRank x ≤ W.V.pointOrbitRank u} ∧
      (W.plus C).V.data.a T - C.V.data.a (whole B.X) ≤ (pair W u).V.data.a T - W.V.pointOrbitRank u := by
  obtain ⟨z,_,hz⟩ := (C.V.domain_isGreatest (whole B.X)).1
  obtain ⟨S,hS,hs,he⟩ := JointGrowth.dense_same_value hd (kernel C W z) (kernel_finite C W z)
  obtain ⟨u,hu⟩ := JointGrowth.nonempty_of_dense hs
  let A := C.freeze z
  have hr : (W.plus C).V.LocalHodgeRepresentation (A.plus W).V := representation_pair
    ((MovingField.right W C).trans (C.quotient_freeze_of_period_zero B.smooth hc z).representation)
    (MovingField.left W C)
  have low (x : B.X) (hx : x ∈ S) : (A.plus W).V.pointOrbitRank x ≤ C.V.pointOrbitRank z := by
    have ht := hr.orbit_le (point x)
    rw [Variation.domain_point, Variation.domain_point] at ht
    exact (ht.trans (hS hx).2).trans_eq hz.symm
  refine ⟨u,(hS hu).1,hs.trans (closure_mono ?_),?_⟩
  · intro x hx
    have h := PairGain.axis_rank_le A (W.freeze u) (W.freeze x) z (he u hu x hx).le
    have inc (D : WeightedVariation B.M w) :=
      D.V.directSum_point_increment (W.freeze x).V (D.weight.trans (W.freeze x).weight.symm) z
    have h' : (pair W u).V.pointOrbitRank x - W.V.pointOrbitRank u ≤
        (A.plus W).V.pointOrbitRank x - C.V.pointOrbitRank z :=
      ((inc (W.freeze u)).le.trans h).trans_eq (inc A).symm
    exact ⟨(hS hx).1,sub_nonpos.mp (h'.trans (sub_nonpos.mpr (low x hx)))⟩
  have hk : (A.plus W).V.pointOrbitRank u - W.V.pointOrbitRank u = cost C W z u :=
    PairGain.rank_restriction A (W.freeze u) z
  have h := (triple_representation C W z hc u).orbit_le T
  have hb := rank_le C W z u T
  have ht := low u hu
  omega

end
end ZilberPink.Coordinates.FrozenOne

namespace ZilberPink.Legendre.HeckeExcess.Orbit
open Set Coordinates TriangleCusp ModelObj Factors AffineLine WeightedVariation
noncomputable section

variable {k : ℕ}

private theorem pull_slot {B D : ModelObj} {f : B.X → D.X} {g : D.X → line.X} {u : B.X → line.X}
    (hf : B.M.RegularInCharts D.M f) (hg : D.M.RegularInCharts line.M g)
    (hu : B.M.RegularInCharts line.M u) (he : g ∘ f = u) :
    pullback hf (pullback hg standard) = pullback hu standard := by
  subst u
  rfl

/-- Adjoining the constant tuple appends its Hodge summands. -/
private theorem adjoin_joint (a : (power k).X) :
    pullback (regular a k) (joint (k+k)) = (joint k).plus ((joint k).freeze a) := by
  let h := (power k).M.regular_const (power k).M a
  change pullback (regular a k) (sum (origin.slotList line standard (k+k))) =
    (sum (origin.slotList line standard k)).plus (pullback h (sum (origin.slotList line standard k)))
  rw [pullback_sum,pullback_sum,←sum_append]
  apply congrArg sum
  simp only [ModelObj.slotList,List.map_map]
  simp only [←List.ofFn_eq_map,←List.ofFn_fin_append]
  apply congrArg List.ofFn
  funext i
  have hs (j : Fin (k+k)) : origin.slot line (k+k) j ∘ adjoin a k = slots a k j :=
    funext fun x => (power k).slot_powerMap origin line (fun _ => Classical.arbitrary origin.X) (slots a k ∘ id) j x
  induction i using Fin.addCases with
  | left j =>
    rw [Fin.append_left]
    exact pull_slot (B := power k) (D := power (k+k)) (regular a k) _ _
      ((hs _).trans (Fin.append_left _ _ _))
  | right j =>
    rw [Fin.append_right]
    exact pull_slot (B := power k) (D := power (k+k)) (regular a k) _
      ((power k).M.regular_const line.M (origin.slot line k j a))
      ((hs _).trans (Fin.append_right _ _ _))

open private freeze_adjoint from ZilberPink.MovingFieldRank in
theorem stationary_pair_rank (a : (power k).X) (T : Subvariety (power k).X) :
    (FrozenOne.pair (MovingField.adjoint (joint k)) a).V.data.a T = (system a k).data.a T := by
  let E := MovingField.adjoint (joint k)
  have he := congrArg (fun W : WeightedVariation (power k).M 1 => W.V.data.a T) (adjoin_joint a)
  refine (E.V.directSum_rank_comm (B := power k) (E.freeze a).V rfl T).trans ?_
  exact (freeze_adjoint (joint k) (joint k) a T).symm.trans he.symm

/-- A Zariski-dense set of points at the stationary floor forces the
excess over that floor to be at most the input dimension. -/
theorem dense_stationary_floor (C : WeightedVariation (power k).M 0)
    (hc : C.V.data.p (whole (power k).X) = 0) (T : Subvariety (power k).X)
    (hd : (T : Set (power k).X) ⊆ closure {x ∈ (T : Set (power k).X) |
      ((MovingField.adjoint (joint k)).plus C).V.pointOrbitRank x ≤ C.V.data.a (whole (power k).X)}) :
    ((MovingField.adjoint (joint k)).plus C).V.data.a T ≤ C.V.data.a (whole (power k).X) + sdim T := by
  let E := MovingField.adjoint (joint k)
  obtain ⟨a,_,hs,he⟩ := FrozenOne.dense_minimum (B := power k) E C hc T hd
  have ha : E.V.pointOrbitRank a = baseRank a := (joint k).V.endomorphisms_pointOrbitRank a
  have hd' : DensePoints a T := by
    refine subset_antisymm (closure_minimal inter_subset_left T.isClosed) (hs.trans (closure_mono ?_))
    rintro x ⟨hx,hx'⟩
    have hh := stationary_pair_rank a (point x)
    rw [Variation.domain_point, Variation.domain_point] at hh
    have hl : (system a k).data.e (point x) ≤ baseRank a := by
      rw [Variation.source_defect_point,←hh,←ha]
      exact hx'
    have hp := (special_iff_floor a (point x)).mpr (hl.antisymm (floor_le a (point x)))
    exact ⟨hx,fun i => hp.2 x rfl i ⟨_,fun y hy => congrArg (fun z => parameters z i) hy⟩⟩
  have h := (special_iff_floor a T).mp ((modular_mordell_lang a T).mp hd')
  rw [Variation.source_defect_sdim,←stationary_pair_rank] at h
  change (FrozenOne.pair E a).V.data.a T - sdim T = baseRank a at h
  change (E.plus C).V.data.a T ≤ _
  omega

end
end ZilberPink.Legendre.HeckeExcess.Orbit

/-!
## Transferring modular Mordell–Lang to moving Hodge systems

A different Legendre tuple can be chosen at every point. We need
the joint rank and both individual ranks to agree. No arithmetic
field or map to the tuple space is part of the input.
-/

namespace ZilberPink.Legendre.HeckeExcess.Orbit
open Coordinates TriangleCusp
noncomputable section

theorem modular_stationary (k : ℕ) :
    (MovingField.adjoint (B:=power k) (TriangleCusp.joint k)).StationaryBound (A:=power k) := by
  intro C hc Y hd
  have ht := dense_stationary_floor C hc Y hd
  have hp := ((TriangleCusp.joint k).V.endomorphisms_period Y).trans (period_dimension Y)
  exact ht.trans_eq (congrArg (_ + ·) hp.symm)

end
end ZilberPink.Legendre.HeckeExcess.Orbit

/-!
## Matching with a single elliptic power

At one fiber of maximal orbit dimension the length of a compressed
elliptic tuple is exactly that dimension. The filling comparison
then supplies an equally ranked tuple at every other point.
-/

namespace ZilberPink.Coordinates.ShortPower

open Set WeightedVariation Legendre.Factors Legendre.TriangleCusp
open ModelObj (origin)
noncomputable section

private abbrev W (k : ℕ) := origin.joint line endStandard k

theorem adjoint_legendre_fills (k : ℕ) :
    (MovingField.adjoint (B:=power k) (Legendre.TriangleCusp.joint k)).V.data.a (whole (power k).X) ≤
      (MovingField.adjoint (B:=power k) (Legendre.TriangleCusp.joint k)).V.data.p (whole (power k).X) := by
  let W := (Legendre.TriangleCusp.joint k).V
  change W.endomorphisms.data.a _ ≤ W.endomorphisms.data.p _
  rw [W.endomorphisms_orbit,W.endomorphisms_period]
  exact (standard_power_domain origin k).trans_le (standard_power_period origin k).ge

variable {A : ModelObj} {U : WeightedVariation A.M 0}

/-- One fixed power suffices for the whole input, with both individual
orbit dimensions equal to that of the joint fiber. -/
theorem Matches.equal_elliptic (h : Matches (A := A) U (B := line) endStandard) :
    let k := (U.V.data.a (whole A.X)).toNat
    U.EqualMatches (A := A) (B := power k) (MovingField.adjoint (B := power k) (joint k)) := by
  intro k
  obtain ⟨x,_,hx⟩ := (U.V.domain_isGreatest (whole A.X)).1
  obtain ⟨j,hj,y,hy⟩ := Matches.short U endStandard h x
  let C := WeightedVariation.pullback (A.M.regular_const (power j).M y) (W j)
  have hl : U.V.pointOrbitRank x ≤ (W j).V.pointOrbitRank y :=
    ((MovingField.left U C).preferred x).choose_spec.self.pointOrbitRank_le.trans_eq hy
  have hr : (W j).V.pointOrbitRank y ≤ (j : ℤ) :=
    (rank_endPower origin (B := line) standard j y).symm.le.trans
      (((joint j).V.domain_isGreatest (whole (power j).X)).2 ⟨y,mem_univ _,rfl⟩ |>.trans_eq
        (standard_power_domain origin j))
  have hjk : j = k := by unfold k; omega
  rw [←hjk]
  let E := MovingField.adjoint (B := power j) (joint j)
  obtain ⟨φ,hφ⟩ := (represents_endPower origin (B := line) standard j).preferred y
  have hd : (joint j).V.pointOrbitRank y = E.V.pointOrbitRank y :=
    ((joint j).V.endomorphisms_pointOrbitRank y).symm
  have hm := orbitMatch_of_represented_match (A := power j) (B := power j) (W j) E
    ((joint j).orbitMatch_self (A := power j) y) hφ.self (joint j).V.representation_endomorphisms hd
  exact (hy.trans hm).equalMatches hx (adjoint_legendre_fills j)

end
end ZilberPink.Coordinates.ShortPower

/-!
## The arithmetic criterion after an elliptic comparison

In a marking at each point it suffices to represent the moving
orbit dimension using finitely many elliptic slots. The number
of slots, and the parameters, can initially depend on the point.
-/

namespace ZilberPink.Coordinates.SpinSweep.Preserves
open ModelConjugation
noncomputable section
variable {A B : ModelObj} {w v : ℤ} {S : WeightedVariation A.M w} {U C : WeightedVariation A.M v}
    {T : WeightedVariation B.M v}

theorem invariant_of_matches (h : Preserves (B:=A) S (U.plus C)) (hc : C.V.data.p (whole A.X) = 0)
    (hm : U.EqualMatches (A:=A) (B:=B) T) (ht : RegularSource (B:=B) T) :
    DomainInvariant (B:=A) S.V := by
  change Invariant (B:=A) S.V.data.a
  rw [funext h.orbit]
  exact invariant_of_matches_stationary hm ht hc

end
end ZilberPink.Coordinates.SpinSweep.Preserves

namespace ZilberPink.Coordinates.ShortPower
open Legendre.Factors Legendre.TriangleCusp ModelConjugation
open ModelObj (origin)
noncomputable section
variable {A : ModelObj} {r : ℕ} {V : Variation A.M r}

theorem MovingMatch.elliptic_rigidity (h : MovingMatch (A:=A) (B:=line) V endStandard) :
    V.MovingRigidity (B:=A) ∧ DomainInvariant (B:=A) V := by
  obtain ⟨z,D,hD⟩ := h
  let k := (D.moving.variation.data.a (whole A.X)).toNat
  have hm := hD.equal_elliptic
  have hr := SpinSweep.Preserves.joint (B:=A) (U:=V.asWeighted) D
  refine ⟨hr.moving_of_match D.zero hm (Legendre.HeckeExcess.Orbit.modular_stationary k),
    hr.invariant_of_matches D.zero hm (RegularSource.self _ (adjoint_legendre_fills k))⟩

theorem MovingMatch.criterion (h : MovingMatch (A:=A) (B:=line) V endStandard) :
    V.FiniteOptima ↔ ∀ Y : Subvariety A.X, 0 < sdim Y → V.data.p Y = sdim Y →
      sdim Y + 2 ≤ V.restrictedMonodromyRank Y → V.InteriorEstimate Y :=
  h.elliptic_rigidity.1.criterion h.elliptic_rigidity.2

end
end ZilberPink.Coordinates.ShortPower
