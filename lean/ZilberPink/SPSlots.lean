import Mathlib.Data.List.FinRange
import ZilberPink.FiberPower

/-!
# Reindexing the retained slots of a coordinate projection

Slots are numbered from the head of the list. A deletion
retains a sublist of the original indices in that order.
-/

namespace ZilberPink.FiberPower.Projection

def size : Projection → ℕ → ℕ
  | .all, i => i
  | .none, _ => 0
  | .keep p, i + 1 => p.size i + 1
  | .drop p, i + 1 => p.size i
  | .keep _, 0 => 0
  | .drop _, 0 => 0

def index : (p : Projection) → (i : ℕ) → Fin (p.size i) → Fin i
  | .all, _ => id
  | .none, _ => Fin.elim0
  | .keep p, i + 1 => Fin.cases 0 fun j => (p.index i j).succ
  | .drop p, i + 1 => fun j => (p.index i j).succ
  | .keep _, 0 => Fin.elim0
  | .drop _, 0 => Fin.elim0

variable {A : Type*}

theorem slots_sublist (p : Projection) (l : List A) : (p.slots l).Sublist l := by
  induction p generalizing l with
  | all => exact List.Sublist.refl _
  | none => exact List.nil_sublist _
  | keep p ih =>
    cases l with
    | nil => exact List.Sublist.refl _
    | cons x l => exact (ih l).cons_cons x
  | drop p ih =>
    cases l with
    | nil => exact List.Sublist.refl _
    | cons x l => exact (ih l).cons x

theorem slots_ofFn (p : Projection) (i : ℕ) (f : Fin i → A) :
    p.slots (List.ofFn f) = List.ofFn (f ∘ p.index i) := by
  induction p generalizing i with
  | all => rfl
  | none => simp [slots, size]
  | keep p ih =>
    cases i with
    | zero => simp [slots, size]
    | succ i =>
      change _ = List.ofFn (fun j : Fin (p.size i + 1) => f (p.keep.index _ j))
      rw [List.ofFn_succ, slots, List.ofFn_succ, ih]
      rfl
  | drop p ih =>
    cases i with
    | zero => simp [slots, size]
    | succ i =>
      rw [List.ofFn_succ, slots, ih]
      rfl

theorem index_sublist (p : Projection) (i : ℕ) :
    ((List.finRange (p.size i)).map (p.index i)).Sublist (List.finRange i) := by
  have h := p.slots_sublist (List.ofFn (id : Fin i → Fin i))
  rw [slots_ofFn] at h
  simpa only [Function.id_comp, List.ofFn_eq_map, List.map_id] using h

end ZilberPink.FiberPower.Projection
