import ZilberPink.BKUAnchorFiberSlices

/-!
# Arithmetic correspondences from successive projections

Freeze each prefix on the diagonal. This gives a correspondence
on the base square and a uniform bound on the number of
irreducible components in each of its fibers.
-/

namespace ZilberPink.Coordinates.OwnEnvelope

open Set ModelObj ProjectiveModel
noncomputable section

variable {B : ModelObj} (hb : B.M.StableOverAlgebraics) {n : ℕ}

def diagonalSlice (T : Subvariety (origin.power B (n+1)).X) (x : B.X) : Set B.X :=
  slice T (diagonal B n x)

theorem mem_power_diagonal {Z : Subvariety B.X} {x : B.X} (hx : x ∈ (Z : Set B.X)) (n : ℕ) :
    diagonal B n x ∈ (PointExcess.power Z n : Set (origin.power B n).X) :=
  (mem_power Z n _).mpr fun j => (slot_diagonal n j x).symm ▸ hx

def ArithmeticRelation (F : B.X → Set B.X) : Prop :=
  Chow.DefinedOverAlgebraics (B.M.segre B.M).chow {u | u.snd ∈ F u.fst}

theorem ArithmeticRelation.action {F : B.X → Set B.X} (h : ArithmeticRelation (B := B) F)
    (σ : ArithmeticAut) (x : B.X) : hb.act σ '' F x = F (hb.act σ x) :=
  B.equivariant_of_definedOverAlgebraics B hb hb F h σ x

include hb in
theorem arithmetic_diagonalSlice {T : Subvariety (origin.power B (n+1)).X}
    (hd : Chow.DefinedOverAlgebraics (origin.power B (n+1)).M.chow (T : Set (origin.power B (n+1)).X)) :
    ArithmeticRelation (B := B) (diagonalSlice T) := by
  let ha := B.M.stableOverAlgebraics_segre B.M hb hb
  let ht := origin.power_stable B origin_stable hb (n+1)
  let f : B.M.Product B.M → (origin.power B (n+1)).X := fun u => Product.mk (diagonal B n u.fst) u.snd
  have hf : (B.M.segre B.M).RegularInCharts (origin.power B (n+1)).M f :=
    ((diagonal_regular B n).comp (B.M.regular_fst B.M)).segreMk (B.M.regular_snd B.M)
  apply ha.defined_of_mapsTo (T.isClosed.preimage hf.continuous)
  intro σ x hx
  have he : f (ha.act σ x) = ht.act σ (f x) := by
    rw [B.M.act_segre B.M hb hb, origin.power_act_succ B origin_stable hb]
    exact congrArg (fun t : (origin.power B n).X => Product.mk t (hb.act σ x.snd)) (diagonal_act hb n σ x.fst)
  change f (ha.act σ x) ∈ (T : Set (origin.power B (n+1)).X)
  rw [he, ← ht.image_eq_of_definedOverAlgebraics hd σ]
  exact mem_image_of_mem _ hx

include hb in
theorem arithmetic_truncate {T : Subvariety (origin.power B (n+1)).X}
    (hd : Chow.DefinedOverAlgebraics (origin.power B (n+1)).M.chow (T : Set (origin.power B (n+1)).X)) :
    Chow.DefinedOverAlgebraics (origin.power B n).M.chow (truncate T : Set (origin.power B n).X) :=
  ((origin.power B n).M.regular_fst B.M).imageClosure_defined
    (origin.power_stable B origin_stable hb (n+1)) (origin.power_stable B origin_stable hb n)
    (fun σ t => congrArg Product.fst (origin.power_act_succ B origin_stable hb n σ t)) hd

def relations : (n : ℕ) → Subvariety (origin.power B n).X → Set (B.X → Set B.X)
  | 0, _ => ∅
  | n+1, T => insert (diagonalSlice T) (relations n (truncate T))

theorem finite_relations (n : ℕ) (T : Subvariety (origin.power B n).X) : (relations n T).Finite := by
  induction n with
  | zero => exact finite_empty
  | succ n ih => exact (ih (truncate T)).insert _

include hb in
theorem arithmetic_relations (n : ℕ) (T : Subvariety (origin.power B n).X)
    (hd : Chow.DefinedOverAlgebraics (origin.power B n).M.chow (T : Set (origin.power B n).X)) :
    ∀ F ∈ relations n T, ArithmeticRelation (B := B) F := by
  induction n with
  | zero => simp [relations]
  | succ n ih =>
    rintro F (rfl | hF)
    · exact arithmetic_diagonalSlice hb hd
    exact ih (truncate T) (arithmetic_truncate hb hd) F hF

theorem bounded_relations (n : ℕ) (T : Subvariety (origin.power B n).X) :
    ∀ F ∈ relations n T, ∃ N : ℕ, ∀ x,
      (maximalMembers (inside (F x))).Finite ∧ (maximalMembers (inside (F x))).ncard ≤ N := by
  induction n with
  | zero => simp [relations]
  | succ n ih =>
    rintro F (rfl | hF)
    · obtain ⟨N, hN⟩ := (origin.power B n).M.bound_components_segreSlice B.M T
      exact ⟨N, fun x => hN (diagonal B n x)⟩
    exact ih (truncate T) F hF

end
end ZilberPink.Coordinates.OwnEnvelope
