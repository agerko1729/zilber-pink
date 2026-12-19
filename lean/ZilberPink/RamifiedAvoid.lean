import ZilberPink.LocalPacketPrime
import ZilberPink.HeightDenominator

/-!
# A small prime avoiding a specified algebraic integer

Clear the inverse using a rational integer bounded
by the multiplicative height. A prime dividing
one plus this denominator works.
-/

namespace ZilberPink.Precision.LineApprox.LocalPacket.Plane

open Polynomial
noncomputable section
open scoped NumberField

variable {E : Type} [Field E] [NumberField E]

theorem exists_prime_over {p : ℕ} (hp : Nat.Prime p) :
    ∃ P : Ideal (𝓞 E), P.IsPrime ∧ (p:𝓞 E) ∈ P := by
  letI : Fact (Nat.Prime p) := ⟨hp⟩
  let I := Ideal.span ({(p:ℤ)} : Set ℤ)
  letI : I.IsPrime := by unfold I; infer_instance
  obtain ⟨P,_,hp,he⟩ := Ideal.exists_ideal_over_prime_of_isIntegral I (⊥ : Ideal (𝓞 E)) (by
    intro a ha
    change (a:𝓞 E) = 0 at ha
    rw [Int.cast_eq_zero.mp ha]
    exact I.zero_mem)
  have hh : (p:ℤ) ∈ I := Ideal.subset_span (Set.mem_singleton _)
  rw [← he] at hh
  exact ⟨P,hp,by simpa only [Ideal.mem_comap,map_natCast] using hh⟩

theorem exists_prime_away {c : 𝓞 E} (hc : c ≠ 0) :
    ∃ (p : ℕ) (P : Ideal (𝓞 E)), Nat.Prime p ∧ P.IsPrime ∧ (p:𝓞 E) ∈ P ∧ c ∉ P ∧
      (p:ℝ) ≤ 1+Height.mulHeight₁ (algebraMap (𝓞 E) E c) := by
  let x := algebraMap (𝓞 E) E c
  have hx : x ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 E) E)).mpr hc
  obtain ⟨n,hn,hb,hz⟩ := ProjectiveHeight.exists_denominator x⁻¹
  let v : 𝓞 E := ⟨(n:E)*x⁻¹,hz⟩
  have he : v*c = n := by
    apply Subtype.ext
    change ((n:E)*x⁻¹)*x = n
    rw [mul_assoc,inv_mul_cancel₀ hx,mul_one]
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (show n+1 ≠ 1 by omega)
  obtain ⟨P,hP,hp'⟩ := exists_prime_over (E:=E) hp
  letI := hP
  refine ⟨p,P,hp,hP,hp',?_,?_⟩
  · intro hv
    have h₁ : (n:𝓞 E) ∈ P := he ▸ P.mul_mem_left v hv
    have h₂ : ((n+1:ℕ):𝓞 E) ∈ P := by
      obtain ⟨m,hm⟩ := hd
      rw [hm,Nat.cast_mul]
      exact P.mul_mem_right _ hp'
    exact P.one_notMem (by simpa only [Nat.cast_add_one,add_sub_cancel_left] using P.sub_mem h₂ h₁)
  · rw [Height.mulHeight₁_inv] at hb
    have hv : (p:ℝ) ≤ n+1 := by exact_mod_cast Nat.le_of_dvd (by omega) hd
    linarith

end
end ZilberPink.Precision.LineApprox.LocalPacket.Plane
