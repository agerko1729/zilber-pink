import ZilberPink.PeriodExchangePair

/-!
# Stability of the family of exchange maps under independent changes of marking
-/

namespace ZilberPink.Coordinates.PeriodSymmetry

open Function Set Filter
open scoped Topology
noncomputable section

open Matrix
variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}

open HodgeSum
variable {f : RationalChange (r+r)} {b c : RationalChange r} (e : RationalChange r)

theorem conj_exchange (hf : f.l = block b.l c.l) : f * exchange e * f⁻¹ = exchange (b*e*c⁻¹) := by
  rw [mul_inv_eq_iff_eq_mul]
  apply RationalChange.eq_of_left_eq
  rw [RationalChange.mul_l,RationalChange.mul_l,hf]
  have ha : (b*e*c⁻¹).l * c.l = b.l * e.l := by
    rw [← RationalChange.mul_l,inv_mul_cancel_right,RationalChange.mul_l]
  have hb : (b*e*c⁻¹).v * b.l = c.l * e.v := by
    rw [← RationalChange.inv_l,← RationalChange.mul_l,_root_.mul_inv_rev,_root_.mul_inv_rev,inv_inv,
      mul_assoc,inv_mul_cancel_right,RationalChange.mul_l,RationalChange.inv_l]
  have hh (v : Vec (r+r)) :
      (block b.l c.l * exchangeMatrix e).mulVec v = (exchangeMatrix (b*e*c⁻¹) * block b.l c.l).mulVec v := by
    rw [← mulVec_mulVec,← mulVec_mulVec]
    apply ext_vec
    · rw [left_mulVec,exchange_left,exchange_left,right_mulVec,mulVec_mulVec,mulVec_mulVec,ha]
    rw [right_mulVec,exchange_right,exchange_right,left_mulVec,mulVec_mulVec,mulVec_mulVec,hb]
  ext i j
  simpa only [exchange,mulVec_single_one,col_apply] using congrFun (hh (Pi.single j 1)) i

def exchanges (Γ : Subgroup (RationalChange r)) := exchange '' (Γ : Set (RationalChange r))

theorem exchange_stable {Γ : Subgroup (RationalChange r)} (hf : f.l = block b.l c.l)
    (hb : b ∈ Γ) (hc : c ∈ Γ) : ∀ x ∈ exchanges Γ, f*x*f⁻¹ ∈ exchanges Γ := by
  rintro _ ⟨g,hg,rfl⟩
  rw [conj_exchange g hf]
  exact mem_image_of_mem _ (Γ.mul_mem (Γ.mul_mem hb hg) (Γ.inv_mem hc))
end
end ZilberPink.Coordinates.PeriodSymmetry
