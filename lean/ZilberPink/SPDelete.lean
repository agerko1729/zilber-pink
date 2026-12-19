import ZilberPink.SPPower

/-!
# Regular coordinate projections of Segre powers

The parameter stays fixed. The surviving slots are indexed
in their original relative order.
-/

namespace ZilberPink.Coordinates.ModelObj

open ProjectiveModel FiberPower

variable (D B : ModelObj)

private noncomputable def retain : (p : Projection) → (i : ℕ) →
    (D.power B i).X → (D.power B (p.size i)).X
  | .all, _ => id
  | .none, i => D.param B i
  | .keep p, i + 1 => fun x => Product.mk (retain p i x.fst) x.snd
  | .drop p, i + 1 => fun x => retain p i x.fst
  | .keep _, 0 => id
  | .drop _, 0 => id

noncomputable def delete (i : ℕ) (p : Projection) : (D.power B i).X → (D.power B (p.size i)).X :=
  D.retain B p i

theorem delete_regular (i : ℕ) (p : Projection) :
    (D.power B i).M.RegularInCharts (D.power B (p.size i)).M (D.delete B i p) := by
  induction p generalizing i with
  | all => exact (D.power B i).M.regular_id
  | none => exact D.param_regular B i
  | keep p ih =>
    cases i with
    | zero => exact D.M.regular_id
    | succ i =>
      exact ((ih i).comp ((D.power B i).M.regular_fst B.M)).segreMk ((D.power B i).M.regular_snd B.M)
  | drop p ih =>
    cases i with
    | zero => exact D.M.regular_id
    | succ i => exact (ih i).comp ((D.power B i).M.regular_fst B.M)

theorem pack_delete (i : ℕ) (p : Projection) (x : (D.power B i).X) :
    D.pack B (p.size i) (D.delete B i p x) = p.run (D.pack B i x) := by
  induction p generalizing i with
  | all => rfl
  | none => rfl
  | keep p ih =>
    cases i with
    | zero => rfl
    | succ i => exact congrArg (fun u => extend u x.snd) (ih i x.fst)
  | drop p ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i x.fst

theorem param_delete (i : ℕ) (p : Projection) :
    D.param B (p.size i) ∘ D.delete B i p = D.param B i := by
  funext x
  have h := congrArg Prod.fst (D.pack_delete B i p x)
  exact h

theorem slot_delete (i : ℕ) (p : Projection) (j : Fin (p.size i)) :
    D.slot B (p.size i) j ∘ D.delete B i p = D.slot B i (p.index i j) := by
  funext x
  have h := congrArg Prod.snd (D.pack_delete B i p x)
  change (D.pack B (p.size i) (D.delete B i p x)).2 = p.slots (D.pack B i x).2 at h
  rw [D.pack_slots, D.pack_slots, p.slots_ofFn] at h
  exact congrFun (List.ofFn_injective h) j

end ZilberPink.Coordinates.ModelObj
