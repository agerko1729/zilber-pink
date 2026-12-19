import ZilberPink.CuspSymmetryDetector

/-!
# The identity and every selected element of the level have bounded integral codes
-/

namespace ZilberPink.Coordinates.CuspSymmetry

open Function Set Filter
open scoped Topology
noncomputable section

open Matrix Tensor Twist PeriodSymmetry JointCusp ComplexGerms
open scoped Matrix.Norms.Elementwise
variable {k d r c : ℕ} {w : ℤ} {a : Fin r → ℤ}
    {Q : Matrix (Fin r) (Fin r) ℚ} {B D : Mat r} {e : RationalChange r}

abbrev Family (Γ : Subgroup (RationalChange r)) (c : ℕ) :=
  {E : Fin c → RationalChange r // Injective E ∧ ∀ i, E i ∈ Γ}

variable {Γ : Subgroup (RationalChange r)} {K : ℕ} (h : Detects w a Q D K)
    (hQ : Γ ≤ isometries Q) (hI : ∀ e ∈ Γ, e.integral)

theorem family_injective (hD : IsUnit D) : Injective (fun E : Family Γ c => code w D E.val) := by
  intro E F he
  apply Subtype.ext
  funext i
  exact RationalChange.eq_of_left_eq (hD.mul_right_cancel (mark_injective w (congrFun he (some i))))

include h hQ hI

theorem Detects.family (E : Family Γ c) (i : Option (Fin c)) :
    WeightDescent.Integral (code w D E.1 i) ∧
      (pairing (liftRep 2 1 w Q) (code w D E.1 i) (code w D E.1 i)).re ≤ K ∧
      ∀ B, Polarized w a Q B →
        (code w D E.1 i ∈ step (tag 2 1 w a) (rep 2 1 w B) 0 ↔ Fixes a B (i.elim 1 E.val)) := by
  have hi : i.elim 1 E.val ∈ Γ := by
    cases i with
    | none => exact Γ.one_mem
    | some i => exact E.2.2 i
  exact h _ (hI _ hi) (hQ hi)

theorem Detects.family_iff (E : Family Γ c) (hB : Polarized w a Q B) :
    (∀ i, code w D E.1 i ∈ step (tag 2 1 w a) (rep 2 1 w B) 0) ↔
      ∀ i, Fixes a B (E.1 i) := by
  have hc (i) := (h.family hQ hI E i).2.2 _ hB
  refine ⟨fun ht i => (hc (some i)).mp (ht _),fun ht i => (hc _).mpr ?_⟩
  cases i with
  | none =>
    intro p
    rw [Option.elim_none,RationalChange.one_l,show (1 : Mat r).mulVec = id from funext one_mulVec,image_id]
  | some i => exact ht i

end
end ZilberPink.Coordinates.CuspSymmetry
