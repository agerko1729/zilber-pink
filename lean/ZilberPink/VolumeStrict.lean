import ZilberPink.VolumeLawTriangle
import ZilberPink.RelativeLawNoLoss

/-!
# Exact separation by the two directed volume gaps
-/

namespace ZilberPink.Transport

open Function Set Filter
open scoped Topology
noncomputable section

namespace Volume

variable {X : Type*} [Lattice X] (V : Volume X)

theorem zero_of_gain {x y : X} (h : V.gain x y = 0) : V.U x y 0 = 0 := by
  have hF : V.F x y 0 = 0 := by rw [F,V.zero,h]
  obtain ⟨r,hr,h₀⟩ := ((V.U_large x y).and (eventually_ge_atTop 0)).exists
  have hu := V.U_step x y h₀
  rw [hr,hF,mul_zero,sub_zero] at hu
  exact le_antisymm hu (V.U_nonneg x y 0)

theorem E_eq_zero_of_le {x y : X} (h : x ≤ y) (he : V.v y ≤ V.v x) : V.E x y = 0 := by
  have hu : V.gain x y = 0 := by rw [gain,sup_eq_right.mpr h,(V.mono h).antisymm he,sub_self]
  have hv : V.gain y x = 0 := by rw [gain,sup_eq_left.mpr h,sub_self]
  rw [E,V.zero_of_gain hu,V.zero_of_gain hv,zero_add]

theorem dist_zero_iff (x y : X) : V.E x y = 0 ↔ V.gain x y = 0 ∧ V.gain y x = 0 := by
  constructor
  · intro h
    have ht := (V.law x y).first_moment_le_norm
    rw [V.second,h,Real.sqrt_zero,V.firstAbove] at ht
    have hx := V.F_nonneg x y 0
    have hy := V.F_nonneg y x 0
    simp only [F,V.zero] at ht hx hy
    constructor <;> linarith only [ht,hx,hy]
  rintro ⟨hu,hv⟩
  rw [E,V.zero_of_gain hu,V.zero_of_gain hv,zero_add]

end Volume

end
end ZilberPink.Transport
