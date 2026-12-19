import ZilberPink.SPCone
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Block matrices for the direct image under a finite cover

The permutation sends a row label to a column label.
The block in that position takes source to target
coordinates in the corresponding sheet.
-/

namespace ZilberPink.Coordinates.DirectImage

open Segre

variable {q r : ℕ} {K : Type*}

def slot (v : Fin (q*r) → K) (i : Fin q) (a : Fin r) := v (index i a)

def join (v : Fin q → Fin r → K) (i : Fin (q*r)) : K :=
  v (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2

@[simp] theorem join_index (v : Fin q → Fin r → K) (i : Fin q) (a : Fin r) :
    join v (index i a) = v i a := by simp [join, index]

theorem all_index (i : Fin (q*r)) : ∃ a b, i = index a b := by
  obtain ⟨⟨a,b⟩, he⟩ := finProdFinEquiv.surjective i
  exact ⟨a,b,he.symm⟩

theorem slot_ext {v u : Fin (q*r) → K} (h : ∀ i, slot v i = slot u i) : v = u := by
  funext x
  obtain ⟨i,a,rfl⟩ := all_index x
  exact congrFun (h i) a

@[simp] theorem slot_join (v : Fin q → Fin r → K) (i : Fin q) : slot (join v) i = v i :=
  funext (join_index v i)

abbrev Block (r : ℕ) (K : Type*) := Matrix (Fin r) (Fin r) K

variable [CommRing K] (σ : Equiv.Perm (Fin q)) (B : Fin q → Block r K)

def blocks : Block (q*r) K := join fun i a => join fun j b => if σ i = j then B i a b else 0

@[simp] theorem blocks_apply (i j : Fin q) (a b : Fin r) :
    blocks σ B (index i a) (index j b) = if σ i = j then B i a b else 0 := by
  simp only [blocks, join_index]

theorem blocks_map {L : Type*} [CommRing L] (f : K →+* L) :
    (blocks σ B).map f = blocks σ (fun i => (B i).map f) := by
  ext x y
  obtain ⟨i,a,rfl⟩ := all_index x
  obtain ⟨j,b,rfl⟩ := all_index y
  by_cases h : σ i = j <;> simp [h]

theorem slot_blocks (v : Fin (q*r) → K) (i : Fin q) :
    slot ((blocks σ B).mulVec v) i = (B i).mulVec (slot v (σ i)) := by
  funext a
  change (∑ k, blocks σ B (index i a) k * v k) = _
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  change (∑ j, ∑ b, blocks σ B (index i a) (index j b) * v (index j b)) = _
  rw [Finset.sum_comm]
  simp [Matrix.mulVec, dotProduct, slot, ite_mul]

end ZilberPink.Coordinates.DirectImage
