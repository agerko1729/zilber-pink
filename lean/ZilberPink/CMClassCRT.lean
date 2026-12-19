import Mathlib.Data.ZMod.Basic
import ZilberPink.CMClassAction

/-!
# Avoiding prescribed prime divisors of the leading coefficient

Two integral shears allow bottom rows congruent to $(0,1)$,
$(1,0)$, or $(1,1)$ at each prime independently. At least
one works for a primitive form, including at the prime two.
-/

namespace ZilberPink.Legendre.CM

open UpperHalfPlane MatrixGroups
noncomputable section
variable {z : ℂ} {m : ℕ} {a b c : ℤ}

private theorem prescribe (u : (p : ℕ) → ZMod p) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    ∃ n : ℤ, ∀ p ∈ S, (n : ZMod p) = u p := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | insert p S hp ih =>
    have h := hS p (Finset.mem_insert_self ..)
    letI : Fact p.Prime := ⟨h⟩
    have h' : ∀ q ∈ S, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    obtain ⟨v,hv⟩ := ih h'
    let D : ℤ := ∏ q ∈ S, (q : ℤ)
    have hd : (D : ZMod p) ≠ 0 := by
      simp only [D,Int.cast_prod,Int.cast_natCast,Finset.prod_ne_zero_iff]
      intro q hq he
      exact hp ((Nat.prime_dvd_prime_iff_eq h (h' q hq)).mp ((ZMod.natCast_eq_zero_iff q p).mp he) ▸ hq)
    obtain ⟨t,ht⟩ := ZMod.intCast_surjective ((u p - (v : ZMod p)) / (D : ZMod p))
    refine ⟨v + t*D,fun q hq => ?_⟩
    rcases Finset.mem_insert.mp hq with rfl | hq
    · rw [Int.cast_add,Int.cast_mul,ht,div_mul_cancel₀ _ hd,add_sub_cancel]
    have he : (D : ZMod q) = 0 := by
      simp only [D,Int.cast_prod,Int.cast_natCast]
      exact Finset.prod_eq_zero hq (ZMod.natCast_self q)
    rw [Int.cast_add,Int.cast_mul,he,mul_zero,add_zero,hv q hq]

private def shear (u v : ℤ) : SL(2,ℤ) := ⟨!![1,v;u,1+u*v],by simp [Matrix.det_fin_two,mul_comm]⟩

private theorem exists_residues (h : Primitive a b c) (p : ℕ) :
    ∃ u v : ZMod p, p.Prime →
      (a : ZMod p) * (1+u*v)^2 - b*(1+u*v)*u + c*u^2 ≠ 0 := by
  by_cases ha : (a : ZMod p) = 0
  · by_cases hc : (c : ZMod p) = 0
    · refine ⟨1,0,fun hp => ?_⟩
      have hb : (b : ZMod p) ≠ 0 := fun hb => h p hp
        ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ha,(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hb,
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hc⟩
      simpa [ha,hc] using hb
    · exact ⟨1,-1,fun _ => by simpa using hc⟩
  · exact ⟨0,0,fun _ => by simpa using ha⟩

theorem Primitive.exists_large_leading (h : Primitive a b c) (B : ℕ) :
    ∃ g : SL(2,ℤ), ∀ p : ℕ, p.Prime → (p : ℤ) ∣ leading a b c g → B < p := by
  choose u v huv using exists_residues h
  let S := (Finset.range (B+1)).filter Nat.Prime
  have hS : ∀ p ∈ S, p.Prime := fun _ hp => (Finset.mem_filter.mp hp).2
  obtain ⟨s,hs⟩ := prescribe u S hS
  obtain ⟨t,ht⟩ := prescribe v S hS
  refine ⟨shear s t,fun p hp hd => ?_⟩
  by_contra! hn
  have hm : p ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hp⟩
  have he := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd
  apply huv p hp
  simpa [leading,shear,hs p hm,ht p hm] using he

end
end ZilberPink.Legendre.CM
