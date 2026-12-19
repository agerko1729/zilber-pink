import ZilberPink.SPPackedFamily
import ZilberPink.SPPower

/-!
# The geometric powers of a family

An input is specified by the subset of the slot model over
each parameter. The power of order i imposes this same
relation on all i slots.
-/

namespace ZilberPink.Coordinates.ModelObj

open Set FiberPower

variable (D B : ModelObj)

noncomputable abbrev packed : PackedModels D.X B.X where
  base := D.power B
  pack := D.pack B
  inj := D.pack_injective B
  length := D.pack_length B
  onto u := D.exists_pack B _ u rfl

theorem push_product {i : ℕ} (Z : Subvariety (D.power B i).X) (Y : Subvariety B.X) :
    (D.packed B).push (i + 1) ((D.power B i).M.productVariety B.M Z Y) =
      FiberPower.step ((D.packed B).push i Z) Y := by
  ext u
  constructor
  · rintro ⟨v, ⟨hv, hx⟩, rfl⟩
    exact ⟨D.pack B i v.fst, ⟨v.fst, hv, rfl⟩, v.snd, hx, rfl⟩
  · rintro ⟨_, ⟨v, hv, rfl⟩, x, hx, rfl⟩
    exact ⟨ProjectiveModel.Product.mk v x, ⟨hv, hx⟩, rfl⟩

variable (A : D.X → Set B.X)

theorem input_succ (i : ℕ) (x : (D.power B (i + 1)).X) :
    x ∈ (D.packed B).input A (i + 1) ↔
      x.fst ∈ (D.packed B).input A i ∧ x.snd ∈ A (D.param B i x.fst) := by
  change (∀ y ∈ x.snd :: (D.pack B i x.fst).2, y ∈ A (D.param B i x.fst)) ↔ _
  rw [List.forall_mem_cons, and_comm]
  rfl

theorem input_zero : (D.packed B).input A 0 = univ :=
  eq_univ_of_forall fun _ _ h => (List.not_mem_nil h).elim

theorem product_inside {i : ℕ} {b : D.X} {Z : Subvariety (D.power B i).X} {Y : Subvariety B.X}
    (hZ : Z ∈ inside ((D.packed B).input A i)) (hb : ∀ u ∈ (D.packed B).push i Z, u.1 = b)
    (hY : Y ∈ inside (A b)) : (D.power B i).M.productVariety B.M Z Y ∈ inside ((D.packed B).input A (i + 1)) := by
  intro x hx
  apply (D.input_succ B A i x).mpr
  have he : D.param B i x.fst = b := hb _ ⟨x.fst, hx.1, rfl⟩
  exact ⟨hZ hx.1, he.symm ▸ hY hx.2⟩

end ZilberPink.Coordinates.ModelObj
