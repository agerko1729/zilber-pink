import ZilberPink.BKUCrossProducts
import ZilberPink.BKUCrossDivisor
import ZilberPink.AffinePowerJoint

/-!
# Ordered powers of a punctured line with a free parameter
-/

namespace ZilberPink.Coordinates.LineProduct

open Set WeightedVariation AffineLine ModelObj ProjectiveModel
noncomputable section
open Classical

variable (D : ModelObj) {P : Finset ℂ} {w : ℤ} (W : WeightedVariation (model P) w) (n : ℕ)

def slot (j : Fin n) : Axis (D.power (base P) n) w :=
  ⟨P, W, D.slot (base P) n j, D.slot_regular (base P) n j⟩

def slots := (List.finRange n).map (slot D W n)

theorem systems_slots : systems (slots D W n) = D.slotList (base P) W n := by
  unfold systems slots ModelObj.slotList
  rw [List.map_map]
  rfl

theorem slots_finitePairs (h : LargeMoving W.V) (Y : Subvariety (D.power (base P) n).X) :
    FinitePairs (slots D W n) Y := by
  apply finitePairs_of_large _ Y
  intro a ha
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp ha
  exact h

theorem retained_power_optima (h : LargeMoving W.V) (Y : Subvariety (D.power (base P) n).X) :
    {Z ∈ optima (D.joint (base P) W n).V.data.e (inside (Y : Set (D.power (base P) n).X)) |
      Retains (slots D W n) Z Y}.Finite := by
  have hh := (slots_finitePairs D W n h Y).optima_finite
  rw [systems_slots] at hh
  exact hh

theorem slots_fiberBound :
    FiberBound (slots D W n).toFinset (whole (D.power (base P) n).X) (sdim (whole D.X)) := by
  intro Z _ hv
  obtain ⟨x, hx⟩ := Z.isIrreducible.1
  apply (D.power (base P) n).dim_le_of_finite_fiber D (D.param_regular (base P) n) hx
  refine (finite_singleton x).subset fun y hy => mem_singleton_iff.mpr ?_
  apply D.power_ext (base P) hy.2
  intro j
  have hj : slot D W n j ∈ (slots D W n).toFinset :=
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)
  exact not_ne_iff.mp fun hn => hv _ hj ⟨y, hy.1, x, hx, hn⟩

theorem slots_dimension :
    sdim (whole D.X) + (slots D W n).toFinset.card ≤ sdim (whole (D.power (base P) n).X) := by
  have hh := List.toFinset_card_le (slots D W n)
  have hl : (slots D W n).length = n := by simp [slots]
  rw [D.dim_power, show sdim (whole (base P).X) = 1 from sdim_whole P, mul_one]
  omega

end
end ZilberPink.Coordinates.LineProduct
