import ZilberPink.BKUFieldProjectorGerm
import ZilberPink.GradingProjectorDrop

/-!
# Persistence of the projector to the point Lie algebra

The rational orthogonal projector, viewed as a vector in the
second endomorphism space, has type (0,0) at the center. Its
persistence on the full germ of an irreducible subvariety detects
whether the center attains the generic orbit dimension.
-/

namespace ZilberPink.Coordinates.Variation

open Set EndHodge GradingProjector
noncomputable section

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (x : X)

def gradingProjector : Projector (form (V.Q x)) (subspace (V.pointLieSpace x)) :=
  let h := V.polarized x x (V.covers x)
  let G := rational_pointGroup V.weight V.label (V.H x x) h.basis
  (exists_projector_lie h (GradingLie.rational_lie G) (GradingLie.closed_lie G)
    (grade_mem_lie V.weight V.label (V.H x x) h.basis)).choose

def gradingVector : Vec ((r*r)*(r*r)) := pack (V.gradingProjector x).val

theorem gradingVector_eq (P : Projector (form (V.Q x)) (subspace (V.pointLieSpace x))) :
    V.gradingVector x = pack P.val :=
  congrArg pack ((V.gradingProjector x).unique P (EndHodge.polarized (V.polarized x x (V.covers x))))

theorem gradingVector_rational (i : Fin ((r*r)*(r*r))) : ∃ q : ℚ, (q:ℂ) = V.gradingVector x i := by
  obtain ⟨k,l,rfl⟩ := exists_index i
  rw [gradingVector,pack_index]
  exact rational_of_fixed (fun σ => congrFun (congrFun ((V.gradingProjector x).rational σ) k) l)

theorem gradingVector_real : star (V.gradingVector x) = V.gradingVector x := by
  funext i
  obtain ⟨q,hq⟩ := V.gradingVector_rational x i
  change star (V.gradingVector x i) = V.gradingVector x i
  simp [←hq]

theorem gradingVector_piece_of_subset {y : X} (hy : y ∈ V.patch x)
    (hle : V.markedGroup x y ⊆ V.markedGroup x x) :
    V.gradingVector x ∈ piece V.endomorphisms.endomorphisms.label (V.endomorphisms.endomorphisms.H x y) 0 := by
  let G := V.markedGroup_rational (V.covers x)
  have h := V.polarized x y hy
  have hg : grade V.weight V.label (V.H x y) ∈ V.pointLieSpace x :=
    lieSpace_mono (V.markedGroup_rational hy) G hle (grade_mem_lie _ _ _ h.basis)
  let P := V.gradingProjector x
  have he := P.commute h (GradingLie.rational_lie G) (GradingLie.closed_lie G) hg
  have hh := (balanced_vector (EndHodge.polarized h) one_ne_zero P.val).mpr he
  rw [vector,one_smul] at hh
  exact (balanced_single (EndHodge.polarized (EndHodge.polarized h)).basis _).mp hh

theorem gradingVector_piece :
    V.gradingVector x ∈ piece V.endomorphisms.endomorphisms.label (V.endomorphisms.endomorphisms.H x x) 0 :=
  V.gradingVector_piece_of_subset x (V.covers x) Subset.rfl

variable {B : ModelObj} (V : Variation B.M r) {Y : Subvariety B.X} {x : B.X}

/-- The ambient model is smooth. The subvariety can be singular at the point. -/
theorem gradingVector_persists_iff (hx : x ∈ (Y : Set B.X)) :
    B.M.Near x (fun y => y ∈ (Y : Set B.X) →
      V.gradingVector x ∈ piece V.endomorphisms.endomorphisms.label (V.endomorphisms.endomorphisms.H x y) 0) ↔
    V.pointOrbitRank x = V.data.a Y := by
  constructor
  · intro h
    refine le_antisymm ((V.domain_isGreatest Y).2 ⟨x,hx,rfl⟩) (le_of_not_gt fun ht => ?_)
    let G := V.markedGroup_rational (V.covers x)
    have ha := grade_mem_lie V.weight V.label (V.H x x) (V.polarized x x (V.covers x)).basis
    apply no_persistence hx (GradingLie.rational_lie G) (GradingLie.closed_lie G) ha ht (V.gradingProjector x) one_ne_zero
    refine (h.and (V.openPatch x x (V.covers x))).mono fun y hy hY => ?_
    rw [vector,one_smul]
    exact (balanced_single (EndHodge.polarized (EndHodge.polarized (V.polarized x y hy.2))).basis _).mpr (hy.1 hY)
  intro h
  have hm := V.group_of_max_orbit_smooth B.smooth hx h
  exact (V.near_markedGroup_of_max_smooth B.smooth (V.covers x) hm).mono
    fun y hy hY => V.gradingVector_piece_of_subset x (hy hY).1 (hy hY).2

end
end ZilberPink.Coordinates.Variation
