import ZilberPink.AAIProduct

/-!
# The inclusion of a summand
-/

namespace ZilberPink.Coordinates.DirectImage

open Segre

variable {q r : ℕ} {K : Type*} [CommRing K]

def insertAt (a : Fin q) : Matrix (Fin (q*r)) (Fin r) K :=
  join fun i b j => if i = a then (1 : Block r K) b j else 0

@[simp] theorem insertAt_apply (a i : Fin q) (b j : Fin r) :
    (insertAt a : Matrix _ _ K) (index i b) j = if i = a then (1 : Block r K) b j else 0 := by
  simp only [insertAt, join_index]

theorem insertAt_map {L : Type*} [CommRing L] (f : K →+* L) (a : Fin q) :
    (insertAt (r := r) a).map f = insertAt a := by
  ext x j
  obtain ⟨i,b,rfl⟩ := all_index x
  by_cases hi : i = a <;> by_cases hj : b = j <;> simp [hi, hj]

@[simp] theorem slot_insert (a i : Fin q) (v : Fin r → K) :
    slot ((insertAt a).mulVec v) i = if i = a then v else 0 := by
  by_cases he : i = a
  · rw [if_pos he]
    funext b
    change (∑ j, insertAt a (index i b) j * v j) = _
    simp only [insertAt_apply, if_pos he]
    exact congrFun (Matrix.one_mulVec v) b
  rw [if_neg he]
  funext b
  simp [slot, Matrix.mulVec, dotProduct, he]

theorem insertAt_injective (a : Fin q) : Function.Injective (insertAt (r := r) (K := K) a).mulVec := by
  intro v u he
  simpa only [slot_insert, if_true] using congrArg (fun x => slot x a) he

theorem insert_blocks (σ : Equiv.Perm (Fin q)) (B : Fin q → Block r K) (a : Fin q) :
    insertAt a * B a = blocks σ B * insertAt (σ a) := by
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  refine slot_ext fun i => ?_
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, slot_blocks, slot_insert, slot_insert]
  by_cases h : i = a
  · subst i
    simp
  rw [if_neg h, if_neg (σ.injective.ne h), Matrix.mulVec_zero]

end ZilberPink.Coordinates.DirectImage
