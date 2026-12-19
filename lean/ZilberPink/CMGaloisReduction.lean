import ZilberPink.CMExpansion
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.CharP.Basic
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Algebraic.Integral

/-!
# Reducing the ring of complex algebraic integers modulo a prime

A fixed nonzero algebraic integer survives every reduction of large
enough prime characteristic. Clear the denominator of its inverse.
-/

namespace ZilberPink.Legendre.CM

open Polynomial
noncomputable section

theorem exists_reduction {p : ℕ} (hp : p.Prime) :
    ∃ (K : Type) (_ : CommRing K) (_ : IsDomain K) (_ : CharP K p), Nonempty (O →+* K) := by
  haveI : Fact p.Prime := ⟨hp⟩
  let I := Ideal.span ({(p:ℤ)} : Set ℤ)
  haveI : I.IsPrime := by unfold I; infer_instance
  obtain ⟨P,_,hP,he⟩ := Ideal.exists_ideal_over_prime_of_isIntegral I (⊥ : Ideal O) (by
    intro a ha
    change (a:O) = 0 at ha
    rw [Int.cast_eq_zero.mp ha]
    exact I.zero_mem)
  haveI := hP
  let f := Ideal.Quotient.mk P
  have hv : (p:ℤ) ∈ I := Ideal.subset_span (Set.mem_singleton _)
  rw [← he] at hv
  have hd : (p:O) ∈ P := by simpa only [Ideal.mem_comap,map_natCast] using hv
  have hc : CharP (O ⧸ P) p := (CharP.charP_iff_prime_eq_zero hp).mpr (by
    rw [← map_natCast f]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hd)
  exact ⟨O ⧸ P,inferInstance,inferInstance,hc,⟨f⟩⟩

theorem survives_reduction {t : O} (ht : t ≠ 0) :
    ∃ B : ℕ, ∀ (p : ℕ), B < p → ∀ (K : Type) [CommRing K] [CharP K p] (f : O →+* K), f t ≠ 0 := by
  have h₀ : (t:ℂ) ≠ 0 := fun h => ht (Subtype.ext h)
  have hi : IsIntegral ℤ (t:ℂ) := t.property
  obtain ⟨d,hd,h⟩ := hi.isAlgebraic.inv.exists_integral_multiple
  let v : O := ⟨d • (t:ℂ)⁻¹,h⟩
  have he : v*t = d := by
    apply Subtype.ext
    change (d • (t:ℂ)⁻¹) * t = d
    rw [zsmul_eq_mul,mul_assoc,inv_mul_cancel₀ h₀,mul_one]
  refine ⟨d.natAbs,fun p hp K _ _ f hh => ?_⟩
  have hk : (d:K) = 0 := by rw [← map_intCast f,← he,map_mul,hh,mul_zero]
  have hv := (CharP.intCast_eq_zero_iff K p d).mp hk
  have hu : p ∣ d.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr hv
  exact hp.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr hd) hu)

theorem aeval_mod_prime {p : ℕ} (hp : p.Prime) {K : Type} [CommRing K] [CharP K p]
    (z : K) (F : Polynomial ℤ) : aeval (z^p) F = (aeval z F)^p := by
  haveI : Fact p.Prime := ⟨hp⟩
  exact aeval_algHom_apply (frobenius K p).toIntAlgHom z F

end
end ZilberPink.Legendre.CM
