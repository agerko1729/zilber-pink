import ZilberPink.BKUFieldRank

/-!
# Rational Lie projectors persistent on an arithmetic envelope
-/

namespace ZilberPink.Coordinates.FieldProjector

open Function Set Filter
open scoped Topology
noncomputable section

open EndHodge GradingProjector
variable {B : ModelObj} {r s : ℕ} {V : Variation B.M r} {x : B.X}

/-- There is no restriction on the denominator of this projector. -/
structure Candidate (V : Variation B.M r) (x : B.X) where
  R : Submodule ℂ (Mat r)
  rational : RationalSpace R
  closed : GradingLie.Closed R
  grade : GradingLie.fiber V x ∈ R
  projection : Projector (form (V.Q x)) (subspace R)

namespace Candidate

variable (T : Candidate (B:=B) V x)

def u := pack T.projection.val

def rank : ℤ := Filtered.rank (parabolicSpace V.label (V.H x x)) T.R

theorem real : star T.u = T.u := by
  funext i
  obtain ⟨k,l,rfl⟩ := exists_index i
  obtain ⟨q,hq⟩ := rational_of_fixed (fun σ => congrFun (congrFun (T.projection.rational σ) k) l)
  change star (T.u _) = T.u _
  simp [u,pack_index,←hq]

theorem piece_of_grade {y : B.X} (hy : y ∈ V.patch x) (hg : Coordinates.grade V.weight V.label (V.H x y) ∈ T.R) :
    T.u ∈ piece V.endomorphisms.endomorphisms.label (V.endomorphisms.endomorphisms.H x y) 0 := by
  have h := V.polarized x y hy
  have hc := T.projection.commute h T.rational T.closed hg
  have he := (balanced_vector (EndHodge.polarized h) one_ne_zero T.projection.val).mpr hc
  rw [vector,one_smul] at he
  exact (balanced_single (EndHodge.polarized (EndHodge.polarized h)).basis _).mp he

theorem central :
    T.u ∈ piece V.endomorphisms.endomorphisms.label (V.endomorphisms.endomorphisms.H x x) 0 :=
  T.piece_of_grade (V.covers x) T.grade

def Persists (Y : Subvariety B.X) : Prop :=
  B.M.Near x (fun y => y ∈ (Y : Set B.X) →
    T.u ∈ piece V.endomorphisms.endomorphisms.label (V.endomorphisms.endomorphisms.H x y) 0)

theorem rank_bound {Y : Subvariety B.X} (hx : x ∈ (Y : Set B.X)) (h : T.Persists Y) :
    V.data.a Y ≤ T.rank := by
  by_contra! ht
  apply no_persistence hx T.rational T.closed T.grade ht T.projection one_ne_zero
  refine (h.and (V.openPatch x x (V.covers x))).mono fun y hy hY => ?_
  rw [vector,one_smul]
  exact (balanced_single (EndHodge.polarized (EndHodge.polarized (V.polarized x y hy.2))).basis _).mpr (hy.1 hY)

def point (V : Variation B.M r) (x : B.X) : Candidate (B:=B) V x where
  R := V.pointLieSpace x
  rational := GradingLie.rational_lie (V.markedGroup_rational (V.covers x))
  closed := GradingLie.closed_lie (V.markedGroup_rational (V.covers x))
  grade := grade_mem_lie _ _ _ (V.polarized x x (V.covers x)).basis
  projection := V.gradingProjector x

end Candidate

end
end ZilberPink.Coordinates.FieldProjector
