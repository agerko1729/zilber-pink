import ZilberPink.MXRank
import ZilberPink.ENVariation
import ZilberPink.MTListRanks

/-!
# Simultaneous orbit dimensions for lists of pure variations

There is no common-weight condition on the input list. The
Hodge torus acts by the same parameter in all slots. The
dimension comes from the joint group, including relations
between the slots. This is a list of pure variations. The
construction does not treat extensions in a mixed variation.
-/

namespace ZilberPink.Coordinates

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}

namespace Variation

theorem endomorphisms_pointOrbitRank (V : Variation M r) (x : X) :
    V.endomorphisms.pointOrbitRank x = V.pointOrbitRank x :=
  EndHodge.orbit_rank V.weight V.label (V.polarized x x (V.covers x)).basis

theorem endomorphisms_orbit [IrreducibleSpace X] (V : Variation M r) (Z : Subvariety X) :
    V.endomorphisms.data.a Z = V.data.a Z := by
  have he := funext V.endomorphisms_pointOrbitRank
  have hh := V.endomorphisms.domain_isGreatest Z
  rw [he] at hh
  exact hh.unique (V.domain_isGreatest Z)

end Variation

structure PureSlot (M : ProjectiveModel X n) where
  r : ℕ
  V : Variation M r

namespace PureSlot

noncomputable def End (S : PureSlot M) : WeightedVariation M 0 :=
  ⟨_, S.V.endomorphisms, rfl⟩

noncomputable def endSum (L : List (PureSlot M)) : WeightedVariation M 0 :=
  WeightedVariation.sum (L.map End)

def rank : List (PureSlot M) → ℕ
  | [] => 0
  | S :: L => S.r + rank L

noncomputable def frame (x : X) : (L : List (PureSlot M)) → JointFrame (rank L) (endSum L).r
  | [] => .single (r := 0) 0 Fin.elim0 1 (by simp)
  | S :: L => .plus (.single S.V.weight S.V.label (S.V.H x x) (S.V.polarized x x (S.V.covers x)).basis)
      (frame x L)

theorem endLabel_frame (x : X) (L : List (PureSlot M)) :
    (frame x L).endLabel = (endSum L).V.label := by
  induction L with
  | nil => exact funext fun i => Fin.elim0 i
  | cons S L ih => exact congrArg (Fin.append (End S).V.label) ih

theorem endBasis_frame (x : X) (L : List (PureSlot M)) :
    (frame x L).endBasis = (endSum L).V.H x x := by
  induction L with
  | nil => exact funext fun i => Fin.elim0 i
  | cons S L ih => exact congrArg (HodgeSum.block ((End S).V.H x x)) ih

theorem pointRank_endSum (L : List (PureSlot M)) (x : X) :
    (endSum L).V.pointOrbitRank x = (frame x L).orbitRank := by
  have hh := (frame x L).endOrbitRank
  simp only [endLabel_frame, endBasis_frame] at hh
  simpa only [Variation.pointOrbitRank, Variation.pointLieSpace, (endSum L).weight] using hh

/-- The largest orbit dimension of the joint group on an irreducible locus. -/
noncomputable def a (L : List (PureSlot M)) (Z : Subvariety X) : ℤ :=
  sSup ((fun x => (frame x L).orbitRank) '' (Z : Set X))

theorem endSum_isGreatest [IrreducibleSpace X] (L : List (PureSlot M)) (Z : Subvariety X) :
    IsGreatest ((fun x => (frame x L).orbitRank) '' (Z : Set X)) ((endSum L).V.data.a Z) := by
  rw [← funext (pointRank_endSum L)]
  exact (endSum L).V.domain_isGreatest Z

theorem a_eq_endSum [IrreducibleSpace X] (L : List (PureSlot M)) (Z : Subvariety X) :
    a L Z = (endSum L).V.data.a Z :=
  (endSum_isGreatest L Z).csSup_eq

end PureSlot
end ZilberPink.Coordinates
