import Mathlib.RingTheory.Filtration
import ZilberPink.AlgebraicLocalGenerators

/-!
# Testing divisibility modulo all powers of the local maximal ideal
-/

namespace ZilberPink.PrimeChart

open IsLocalRing
noncomputable section

variable {R : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

theorem dvd_of_approx {a b : R} (h : ∀ k : ℕ, ∃ u, a - b * u ∈ maximalIdeal R ^ (k+1)) : b ∣ a := by
  let I := maximalIdeal R
  let J := Ideal.span {b}
  let f := Ideal.Quotient.mk J
  have hb : f b = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton b))
  have ht : f a ∈ (⨅ k : ℕ, I^k • ⊤ : Submodule R (R ⧸ J)) := by
    refine (Submodule.mem_iInf _).mpr fun k => ?_
    obtain ⟨u,hu⟩ := h k
    have he : f a = (a - b * u) • (1 : R ⧸ J) := by
      rw [Algebra.smul_def,mul_one]
      change f a = f (a - b * u)
      rw [map_sub,map_mul,hb,zero_mul,sub_zero]
    rw [he]
    exact Submodule.smul_mem_smul (Ideal.pow_le_pow_right (Nat.le_succ k) hu) Submodule.mem_top
  rw [I.iInf_pow_smul_eq_bot_of_isLocalRing Ideal.IsPrime.ne_top',Submodule.mem_bot] at ht
  exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp ht)

end
end ZilberPink.PrimeChart
