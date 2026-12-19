import ZilberPink.IsogenyHeightPowers
import ZilberPink.ABMScale

/-!
# A determinant condition using subpower bit lengths

Polynomial determinant growth implies the following weaker
condition. For the witness test only the bit length of the
minimum determinant needs a subpower bound.
-/

namespace ZilberPink.Legendre.IsogenyHeight

open Coordinates CM
noncomputable section
open Factors Filter Precision

/-- Uniform control of the bit lengths of matches for pairs
with field degree and logarithmic height bounded by the argument. -/
def DeterminantBits : Prop :=
  ∃ H : ℕ → ℕ, Subpower atTop H id ∧ ∀ᶠ b : ℕ in atTop,
    ∀ {x y : ℂ}, x ∉ twice → y ∉ twice → Cost x b → Cost y b → x ∉ exceptional → PeriodMatch x y →
      BoundedMatch ((Patch.pick x).value x) ((Patch.pick y).value y) (2^H b)

theorem bits_power (k n : ℕ) : k^n ≤ 2^(bandBits k*n) := by
  rw [pow_mul]
  apply Nat.pow_le_pow_left
  exact (Nat.lt_pow_succ_log_self one_lt_two k).le.trans (Nat.pow_le_pow_right (by decide) (by unfold bandBits; omega))

theorem DeterminantBound.bits (h : DeterminantBound) : DeterminantBits := by
  obtain ⟨N,hN⟩ := h
  refine ⟨fun b => bandBits b*N,(subpower_bandBits tendsto_id).mul (subpower_const tendsto_id _),?_⟩
  filter_upwards [eventually_ge_atTop 2] with b hb x y hx hy hX hY hn hm
  exact (hN hb hx hy hX hY hn hm).mono (bits_power b N)

theorem DeterminantBits.control (h : DeterminantBits) (k : ℕ) (hk : 0 < k) :
    ∃ H : ℕ → ℕ, Subpower atTop H id ∧ ∀ᶠ b : ℕ in atTop, 0 < H b ∧
      ∀ {I : Type} (u : I → ℂ), (∀ i, u i ∉ twice) → (∀ i, Cost (u i) (b^k)) →
        Control (periods u) (2^H b) := by
  obtain ⟨D,hD,hd⟩ := h
  obtain ⟨C,_,hc⟩ := discriminant_arithmeticCost
  obtain ⟨t,ht⟩ := absorb_constant C (k*4)
  let v := fun b : ℕ => b^k
  have hv : Tendsto v atTop atTop := tendsto_atTop.mpr fun c =>
    (eventually_ge_atTop c).mono fun b hb => hb.trans (Nat.le_self_pow hk.ne' _)
  have he : Subpower atTop (D ∘ v) v := fun t => hv.eventually (hD t)
  let H := fun b => max 1 (max (D (v b)) (bandBits b*t))
  have he' : Subpower atTop (D ∘ v) id := he.of_power_scale hk (.of_forall fun _ => le_rfl)
  refine ⟨H,(subpower_const tendsto_id 1).max
    (he'.max ((subpower_bandBits tendsto_id).mul (subpower_const tendsto_id _))),?_⟩
  filter_upwards [eventually_ge_atTop 2,hv.eventually hd] with b hb hd
  refine ⟨zero_lt_one.trans_le (le_max_left ..),fun {I} u hu ha => ⟨fun i hi => ?_,fun i j hi hj => ?_⟩⟩
  · have h' : u i ≠ 0 ∧ u i ≠ 1 := by simpa [twice] using hu i
    have hi' := mem_discIndex (show u i ∈ exceptional from ⟨h'.1,h'.2,hi⟩)
    have hh : discIndex (u i) ≤ b^t := ht hb (by
      simpa only [Nat.cast_pow,pow_mul] using hc (i:=0) (ha i) hi')
    exact ⟨_,(hh.trans (bits_power b t)).trans (Nat.pow_le_pow_right (by decide)
      ((le_max_right ..).trans (le_max_right ..))),primitivePoints_subset _ hi'.2⟩
  exact (hd (hu i) (hu j) (ha i) (ha j) (fun e => hi e.2.2) hj).mono
    (Nat.pow_le_pow_right (by decide) ((le_max_left ..).trans (le_max_right ..)))

end
end ZilberPink.Legendre.IsogenyHeight
