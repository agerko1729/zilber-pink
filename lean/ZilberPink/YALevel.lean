import ZilberPink.YABasis

/-!
# Pointed systems under scalar reduction
-/

namespace ZilberPink.Trace
open Matrix
noncomputable section

variable {F D T R S : Type*} [Group F] [Fintype D] [DecidableEq D] [Fintype T]
  [CommRing R] [CommRing S] (f : R →+* S)

def reduce (X : Pointed F D R) : Pointed F D S :=
  ⟨f.mapMatrix.toMonoidHom.comp X.P, f ∘ X.row⟩

def reduceUnit : (Matrix D D R)ˣ →* (Matrix D D S)ˣ :=
  Units.map f.mapMatrix.toMonoidHom

theorem reduce_rebase (X : Pointed F D R) (α : F →* F) (C : (Matrix D D R)ˣ) :
    reduce f (rebase X α C) = rebase (reduce f X) α (reduceUnit f C) := by
  apply pointed_ext
  · apply MonoidHom.ext
    intro x
    change f.mapMatrix ((↑C⁻¹ : Matrix D D R) * X.P (α x) * (C : Matrix D D R)) = _
    rw [map_mul, map_mul]
    rfl
  · funext i
    exact f.map_vecMul _ _ i

theorem reduce_basis (e : D) (w : T → F) (b : D → T → R)
    (X : Pointed F D R) (α : F →* F) :
    f.mapMatrix (basisMatrix e w b X α) =
      basisMatrix e w (fun i a => f (b i a)) (reduce f X) α := by
  ext i j
  rw [basisMatrix_map]
  simp only [basisMatrix, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rfl

theorem reduce_normalized {e : D} {w : T → F} {b : D → T → R} {X : Pointed F D R}
    (h : Normalized X e w b) : Normalized (reduce f X) e w (fun i a => f (b i a)) := by
  have he := reduce_basis f e w b X (MonoidHom.id F)
  rw [h.basisMatrix_id, map_one] at he
  exact fun j k => congrArg (fun A => A k j) he.symm

theorem reduce_fixes {e : D} {C : (Matrix D D R)ˣ} (hc : FixesColumn e (C : Matrix D D R)) :
    FixesColumn e (reduceUnit f C : Matrix D D S) := by
  intro i
  change f ((C : Matrix D D R) i e) = _
  rw [hc, ← map_one f.mapMatrix]
  rfl

end
end ZilberPink.Trace
