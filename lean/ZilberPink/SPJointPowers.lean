import ZilberPink.SPPowerInput
import ZilberPink.SPDelete
import ZilberPink.MTListSingle

/-!
# The joint variation on powers of a family

The parameter carries no Hodge data. Each slot contributes
the pullback of the same polarized variation on the slot
model. Deleting slots is a regular map with a sublist of the
original Hodge structures.
-/

namespace ZilberPink.Coordinates.ModelObj

open Set FiberPower

variable (D B : ModelObj) (A : D.X → Set B.X)

def ClosedFamily : Prop := IsClosed {u : D.M.Product B.M | u.snd ∈ A u.fst}

theorem closed_inputs (hA : D.ClosedFamily B A) (i : ℕ) : IsClosed ((D.packed B).input A i) := by
  induction i with
  | zero => rw [input_zero]; exact isClosed_univ
  | succ i ih =>
    let T := D.power B i
    let f := fun x : T.M.Product B.M => (ProjectiveModel.Product.mk (D.param B i x.fst) x.snd : D.M.Product B.M)
    have hf : (T.M.segre B.M).RegularInCharts (D.M.segre B.M) f :=
      ((D.param_regular B i).comp (T.M.regular_fst B.M)).segreMk (T.M.regular_snd B.M)
    have he : (D.packed B).input A (i + 1) = ProjectiveModel.Product.fst ⁻¹' (D.packed B).input A i ∩
        f ⁻¹' {u | u.snd ∈ A u.fst} := Set.ext (D.input_succ B A i)
    rw [he]
    exact (ih.preimage (T.M.regular_fst B.M).continuous).inter (hA.preimage hf.continuous)

theorem closed_fibers (hA : D.ClosedFamily B A) (b : D.X) : IsClosed (A b) :=
  hA.preimage (D.M.regular_mk_left B.M b).continuous

variable {w : ℤ} (W : WeightedVariation B.M w)

noncomputable def slotList (i : ℕ) : List (WeightedVariation (D.power B i).M w) :=
  (List.finRange i).map fun j => WeightedVariation.pullback (D.slot_regular B i j) W

noncomputable def joint (i : ℕ) : WeightedVariation (D.power B i).M w :=
  WeightedVariation.sum (D.slotList B W i)

theorem joint_zero : D.joint B W 0 = WeightedVariation.empty D.M w := rfl

theorem joint_one : D.joint B W 1 = WeightedVariation.pullback (D.M.regular_snd B.M) W := by
  change WeightedVariation.sum [WeightedVariation.pullback (D.M.regular_snd B.M) W] = _
  exact WeightedVariation.sum_singleton _

theorem joint_quotient (i : ℕ) (p : Projection) :
    (D.joint B W i).V.LocalHodgeQuotient ((D.joint B W (p.size i)).V.pullback (D.delete_regular B i p)) :=
  WeightedVariation.quotient_of_pullback_sublist _ (WeightedVariation.pullback_sublist_of_projections
    (D.delete_regular B i p) (D.slot_regular B i) (D.slot_regular B (p.size i)) W
    (p.index_sublist i) (fun j _ => D.slot_delete B i p j))

noncomputable abbrev powerFamily : Family D.X B.X := (D.packed B).family A W (D.joint B W)

theorem power_project (i : ℕ) (p : Projection) (Z : Subvariety (D.power B i).X) :
    (D.powerFamily B A W).project p ((D.packed B).push i Z) =
      (D.packed B).push (p.size i) ((D.delete_regular B i p).imageClosure Z) :=
  (D.packed B).project_push A W _ (D.delete_regular B i p) p (D.pack_delete B i p) Z

theorem delete_inside (hA : D.ClosedFamily B A) {i : ℕ} (p : Projection)
    {Z : Subvariety (D.power B i).X} (hZ : Z ∈ inside ((D.packed B).input A i)) :
    (D.delete_regular B i p).imageClosure Z ∈ inside ((D.packed B).input A (p.size i)) := by
  apply closure_minimal _ (D.closed_inputs B A hA _)
  rintro _ ⟨x, hx, rfl⟩
  change PackedModels.permissible A (D.pack B _ (D.delete B i p x))
  rw [pack_delete]
  exact fun y hy => hZ hx y ((p.slots_sublist _).subset hy)

end ZilberPink.Coordinates.ModelObj
