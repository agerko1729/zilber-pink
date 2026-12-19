import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.ZMod.Units
import Mathlib.GroupTheory.Index

/-!
# Recovering a cyclic subgroup from fixed cosets
-/

namespace ZilberPink.RiemannCover.Inertia

variable {H : Type} [Group H] [Finite H] {x y : H}

private theorem power_of_fixed (h : ∃ u : H ⧸ Subgroup.zpowers x, y • u = u) :
    ∃ (k : ℕ) (v : H), SemiconjBy v (x^k) y := by
  obtain ⟨u,hu⟩ := h
  let v := Quotient.out u
  have he : (v : H ⧸ Subgroup.zpowers x) = (y*v : H) := by
    change (v : H ⧸ Subgroup.zpowers x) = y • (v : H ⧸ Subgroup.zpowers x)
    rw [show (v : H ⧸ Subgroup.zpowers x) = u from Quotient.out_eq _,hu]
  obtain ⟨k,hk⟩ := mem_powers_iff_mem_zpowers.mpr (QuotientGroup.eq.mp he)
  refine ⟨k,v,?_⟩
  change v*x^k = y*v
  change x^k = v⁻¹ * (y*v) at hk
  rw [hk,mul_inv_cancel_left]

omit [Finite H] in
private theorem fixed_self (x : H) : ∃ u : H ⧸ Subgroup.zpowers x, x • u = u := by
  refine ⟨(1:H),?_⟩
  change ((x*1 : H) : H ⧸ Subgroup.zpowers x) = (1:H)
  apply Eq.symm
  rw [QuotientGroup.eq,mul_one,inv_one,one_mul]
  exact Subgroup.mem_zpowers _

theorem conjugate_power_of_cosets
    (h : ∀ K : Subgroup H, (∃ u : H ⧸ K, y • u = u) ↔ ∃ u : H ⧸ K, x • u = u) :
    ∃ (k : ℕ) (v : H), k.Coprime (orderOf x) ∧ SemiconjBy v (x^k) y := by
  obtain ⟨k,v,hv⟩ := power_of_fixed ((h _).mpr (fixed_self x))
  obtain ⟨l,w,hw⟩ := power_of_fixed ((h _).mp (fixed_self y))
  have hx := SemiconjBy.orderOf_eq v hv
  have hy := SemiconjBy.orderOf_eq w hw
  have he : orderOf y = orderOf x := Nat.dvd_antisymm
    (hx ▸ orderOf_pow_dvd (x := x) k) (hy ▸ orderOf_pow_dvd (x := y) l)
  rw [he,orderOf_pow,Nat.div_eq_self] at hx
  exact ⟨k,v,Nat.Coprime.symm (hx.resolve_left (orderOf_pos x).ne'),hv⟩

theorem adjust_power {k : ℕ} (hk : k.Coprime (orderOf x)) (B : ℕ) (hB : B ≠ 0) :
    ∃ l : ℕ, l.Coprime B ∧ x^l = x^k := by
  let n := orderOf x
  let m := n*B
  have hd : n ∣ m := dvd_mul_right _ _
  haveI : NeZero m := ⟨mul_ne_zero (orderOf_pos x).ne' hB⟩
  obtain ⟨u,hu⟩ := ZMod.unitsMap_surjective hd (ZMod.unitOfCoprime k hk)
  let l := u.val.val
  have hc : l.Coprime m := ZMod.val_coe_unit_coprime u
  refine ⟨l,hc.of_dvd_right (dvd_mul_left _ _),pow_eq_pow_iff_modEq.mpr ?_⟩
  have he : (l : ZMod n) = k := by
    have hv := congrArg Units.val hu
    change ZMod.castHom hd (ZMod n) u.val = k at hv
    rw [← ZMod.natCast_zmod_val u.val,map_natCast] at hv
    exact hv
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp he

end ZilberPink.RiemannCover.Inertia
