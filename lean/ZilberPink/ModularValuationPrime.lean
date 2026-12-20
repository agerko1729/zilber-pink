import ZilberPink.LegendreDeltaRational
import ZilberPink.CMExpansion
import Mathlib.RingTheory.Valuation.LocalSubring

/-! Valuation subrings of the complex numbers above a rational prime. -/

namespace ZilberPink.Legendre.ModularValuation

open CM Set Function Filter
open scoped Topology
noncomputable section

theorem exists_over_prime {p : ℕ} (hp : p.Prime) :
    ∃ V : ValuationSubring ℂ, ∀ m : ℕ, (m : ℂ) ∈ V.nonunits ↔ p ∣ m := by
  have h : (p : ℂ)⁻¹ ∉ O.toSubring := by
    intro ht
    have hi : IsIntegral ℤ (((p : ℚ)⁻¹ : ℚ) : ℂ) := by
      rw [Rat.cast_inv,Rat.cast_natCast]
      exact ht
    obtain ⟨n,hn⟩ := rat_integer_of_integral hi
    have hc : 1 < (p : ℚ) := by exact_mod_cast hp.one_lt
    have h₀ : 0 < (n : ℚ) := hn ▸ inv_pos.mpr (zero_lt_one.trans hc)
    have h₁ : (n : ℚ) < 1 := hn ▸ inv_lt_one_of_one_lt₀ hc
    have : 0 < n := by exact_mod_cast h₀
    have : n < 1 := by exact_mod_cast h₁
    omega
  obtain ⟨V,_,hV⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn h
  have hh := V.mem_nonunits_iff_or.mpr (Or.inr hV)
  refine ⟨V,fun m => ⟨fun hm => ?_,?_⟩⟩
  · by_contra hn
    have hc := (hp.coprime_iff_not_dvd).mpr hn
    have he := Nat.gcd_eq_gcd_ab p m
    rw [hc.gcd_eq_one] at he
    have he' : (1:ℂ) = (p : ℂ) * (Nat.gcdA p m : ℂ) + (m : ℂ) * (Nat.gcdB p m : ℂ) := by exact_mod_cast he
    have h₁ : (1:ℂ) ∈ V.nonunits := by
      rw [he']
      simpa only [zsmul_eq_mul,mul_comm] using
        V.nonunits.add_mem (V.nonunits.zsmul_mem hh (Nat.gcdA p m)) (V.nonunits.zsmul_mem hm (Nat.gcdB p m))
    simp [V.mem_nonunits_iff_or,V.one_mem] at h₁
  rintro ⟨k,rfl⟩
  simpa only [Nat.cast_mul,nsmul_eq_mul,mul_comm] using V.nonunits.nsmul_mem hh k

variable (V : ValuationSubring ℂ)

theorem inv_notMem_iff {z : ℂ} (hz : z ≠ 0) : z⁻¹ ∉ V ↔ z ∈ V.nonunits := by
  rw [V.mem_nonunits_iff_or,or_iff_right hz]

theorem one_pole {x a b : ℂ} (hab : a - b ∉ V.nonunits) : (x-a)⁻¹ ∈ V ∨ (x-b)⁻¹ ∈ V := by
  by_contra! h
  have ha := V.mem_nonunits_iff_or.mpr (Or.inr h.1)
  have hb := V.mem_nonunits_iff_or.mpr (Or.inr h.2)
  exact hab (by rw [show a-b = (x-b)-(x-a) by ring];exact V.nonunits.sub_mem hb ha)

theorem same_pole {x a b : ℂ} (hab : a-b ∈ V.nonunits) (ha : x ≠ a) (hb : x ≠ b) :
    (x-a)⁻¹ ∈ V ↔ (x-b)⁻¹ ∈ V := by
  rw [←not_iff_not,inv_notMem_iff V (sub_ne_zero.mpr ha),inv_notMem_iff V (sub_ne_zero.mpr hb)]
  constructor
  · intro h;rw [show x-b = x-a+(a-b) by ring];exact V.nonunits.add_mem h hab
  intro h;rw [show x-a = x-b-(a-b) by ring];exact V.nonunits.sub_mem h hab

end
end ZilberPink.Legendre.ModularValuation
