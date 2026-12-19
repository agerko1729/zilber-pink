import ZilberPink.ABWAdapt
import ZilberPink.ABWLeast

/-!
# Subpower bounds for unimodular coordinates

The input list has fixed width and ambient rank.
Both the adapted basis and its inverse have subpower
size when the list does.
-/

namespace ZilberPink.DyadicOrbit

open Module
noncomputable section

local notation "R" => ℤ_[2]

namespace ShortRows

variable {q n : ℕ}

open Filter

variable {I : Ultrafilter ℕ} {u t : ℕ → ℕ} (hu : Tendsto u (I : Filter ℕ) atTop)

include hu in
private theorem small_turn (h : Subpower I t u) :
    Subpower I (fun i => Frame.turnBound q (t i)) u := by
  have hh := h.mul h
  have hb := Subpower.add hu (Subpower.add hu (subpower_const hu 2) ((subpower_const hu 3).mul hh)) (hh.mul hh)
  exact Subpower.add hu h (((subpower_const hu q).mul hb).mul h)

include hu in
private theorem small_pivot (h : Subpower I t u) (k : ℕ) :
    Subpower I (fun i => Frame.pivotBound q (t i) k) u := by
  induction k with
  | zero => exact h
  | succ k ih => exact small_turn hu ih

include hu in
theorem small_adapt (h : Subpower I t u) (k : ℕ) :
    Subpower I (fun i => Frame.adaptBound q (t i) k) u := by
  induction k with
  | zero => exact Subpower.add hu h (subpower_const hu _)
  | succ k ih => exact small_pivot hu ih q

include hu in
theorem small_frames {B : ℕ → Fin n → ZVec q} (hB : Subpower I (fun i => size (B i)) u) :
    ∃ (F : ℕ → Frame q) (J : ℕ → Finset (Fin q)), Subpower I (fun i => (F i).weight) u ∧
      ∀ i, (F i).space (J i) = saturation (columns (B i)) := by
  choose F J hb he using fun i => Frame.adapted (B i)
  exact ⟨F,J,subpower_of_le (small_adapt hu hB n) (Eventually.of_forall hb),he⟩

end ShortRows

end
end ZilberPink.DyadicOrbit
