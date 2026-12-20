import ZilberPink.BKUAnchorPower

/-!
# Selecting and repeating slots in a joint power
-/

namespace ZilberPink.Coordinates.RelativeExcess

open Function Set Filter
open scoped Topology
noncomputable section

open ProjectiveModel OwnEnvelope

open ModelObj WeightedVariation
variable {B : ModelObj} {w : ℤ} (hb : B.M.StableOverAlgebraics) (W : WeightedVariation B.M w)
variable {n m : ℕ}

def selectSlots (B : ModelObj) {n : ℕ} : (m : ℕ) → (Fin m → Fin n) →
    (origin.power B n).X → (origin.power B m).X
  | 0, _, _ => Classical.arbitrary origin.X
  | m+1, s, y => ⟨selectSlots B m (fun i => s i.succ) y,origin.slot B n (s 0) y⟩

theorem regular_select (B : ModelObj) (s : Fin m → Fin n) :
    (origin.power B n).M.RegularInCharts (origin.power B m).M (selectSlots B m s) := by
  induction m with
  | zero => exact (origin.power B n).M.regular_const origin.M _
  | succ m ih => exact (ih _).segreMk (origin.slot_regular B n (s 0))

theorem slot_select (s : Fin m → Fin n) (j : Fin m) (y : (origin.power B n).X) :
    origin.slot B m j (selectSlots B m s y) = origin.slot B n (s j) y := by
  induction m with
  | zero => exact j.elim0
  | succ m ih => exact Fin.cases rfl (fun i => ih _ i) j

theorem slot_ext {y z : (origin.power B n).X} (h : ∀ j, origin.slot B n j y = origin.slot B n j z) :
    y = z := by
  induction n with
  | zero => exact Subsingleton.elim (α:=origin.X) _ _
  | succ n ih => exact Product.ext (ih (fun j => h j.succ)) (h 0)

theorem select_act (s : Fin m → Fin n) (σ : ArithmeticAut) (y : (origin.power B n).X) :
    selectSlots B m s ((origin.power_stable B origin_stable hb n).act σ y) =
      (origin.power_stable B origin_stable hb m).act σ (selectSlots B m s y) := by
  apply slot_ext (B:=B) (n:=m)
  intro j
  simp only [slot_select,origin.slot_act B origin_stable hb]

theorem represents_select (s : Fin m → Fin n) :
    (origin.joint B W n).V.LocalHodgeRepresentation ((origin.joint B W m).V.pullback (regular_select B s)) := by
  let h := regular_select B s
  change (origin.joint B W n).V.LocalHodgeRepresentation (pullback h (sum (origin.slotList B W m))).V
  rw [pullback_sum]
  apply representation_sum
  intro U hU
  obtain ⟨_,ht,rfl⟩ := List.mem_map.mp hU
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp ht
  change (origin.joint B W n).V.LocalHodgeRepresentation ((W.V.pullback (origin.slot_regular B m j)).pullback h)
  rw [W.V.pullback_comp_eq (A:=origin.power B n) (B:=origin.power B m) _ h
    (origin.slot_regular B n (s j)) (funext (slot_select s j))]
  have hj : pullback (origin.slot_regular B n (s j)) W ∈ origin.slotList B W n :=
    List.mem_map.mpr ⟨s j,List.mem_finRange _,rfl⟩
  exact (quotient_of_mem hj).representation

end
end ZilberPink.Coordinates.RelativeExcess
