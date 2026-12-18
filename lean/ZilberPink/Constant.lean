import Mathlib.Analysis.Analytic.Constructions
import ZilberPink.Conjecture

/-!
# Constant variations on a projective model

This gives a construction in the coordinate atlas, starting with a single
polarized Hodge structure. The changes of marking are integral identities.
-/

namespace ZilberPink.Coordinates

open Filter Set
variable {X : Type} [TopologicalSpace X] {n r : ℕ} (M : ProjectiveModel X n)

theorem ProjectiveModel.near_of_forall {P : X → Prop} (x : X) (h : ∀ y, P y) :
    M.Near x P := by
  have hex : ∃ j, M.rep x j ≠ 0 := by
    by_contra! hh
    exact M.nonzero x (funext hh)
  obtain ⟨j, hj⟩ := hex
  exact ⟨j, hj, Set.univ, univ_mem, fun y _ _ => h y⟩

theorem zero_in_columnSpace (B : Mat r) (s : Set (Fin r)) : 0 ∈ columnSpace B s :=
  ⟨0, fun _ _ => rfl, Matrix.mulVec_zero B⟩

variable (w : ℤ) (label : Fin r → ℤ) (Q : Matrix (Fin r) (Fin r) ℚ) (B : Mat r)
  (h : Polarized w label Q B)

/-- Constant splitting, filtration and lattice. -/
noncomputable def constantVariation : Variation M r where
  weight := w
  label := label
  patch _ := Set.univ
  covers _ := Set.mem_univ _
  openPatch _ x _ := M.near_of_forall x (fun _ => Set.mem_univ _)
  change _ _ _ := 1
  id_change _ _ _ := rfl
  cocycle _ _ _ _ _ _ _ := one_mul _
  locallyConstant _ _ x _ _ := M.near_of_forall x (fun _ => rfl)
  Q _ := Q
  H _ _ := B
  polarized _ _ _ := h
  isometry := by
    intro i j x _ _ v u
    dsimp only
    simp
  compatibility := by
    intros
    simp
  transversality := by
    intro i d f _ _
    refine ⟨fun _ => B, ?_, ?_, ?_⟩
    · exact fun _ _ => analyticAt_const
    · exact Eventually.of_forall (fun _ => ⟨h.basis, fun _ => rfl⟩)
    · intro v j
      have ht : (fun i => tangent (fun _ : Vec d => B) v i j) = 0 := by
        ext i
        simp [tangent]
      rw [ht]
      exact zero_in_columnSpace _ _

theorem constant_conclusion [IrreducibleSpace X] (hs : M.Smooth) (A : Set X) :
    LocusConclusion (constantVariation M w label Q B h).data A :=
  conclusion_of_constant_frames _ hs (fun _ _ => rfl) A

end ZilberPink.Coordinates
