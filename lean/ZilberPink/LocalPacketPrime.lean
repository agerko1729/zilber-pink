import ZilberPink.LineApproxGenerator
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.GoingUp

/-!
# An element of valuation one at a prescribed prime
-/

namespace ZilberPink.Precision.LineApprox.LocalPacket

open Polynomial
noncomputable section
open scoped NumberField

variable (E : Type) [Field E] [NumberField E]

theorem exists_prime : ∃ P : Ideal (𝓞 E), P.IsPrime ∧ 2 ∈ P := by
  let I := Ideal.span ({((2:ℕ):ℤ)} : Set ℤ)
  letI : I.IsPrime := by unfold I; infer_instance
  obtain ⟨P,_,hp,he⟩ := Ideal.exists_ideal_over_prime_of_isIntegral I (⊥ : Ideal (𝓞 E)) (by
    intro a ha
    change (a:𝓞 E) = 0 at ha
    rw [Int.cast_eq_zero.mp ha]
    exact I.zero_mem)
  have hh : ((2:ℕ):ℤ) ∈ I := Ideal.subset_span (Set.mem_singleton _)
  rw [← he] at hh
  simpa using (show ∃ P : Ideal (𝓞 E), P.IsPrime ∧ algebraMap ℤ (𝓞 E) 2 ∈ P from ⟨P,hp,hh⟩)

variable {E}

theorem exists_local_generator (P : Ideal (𝓞 E)) (hP : P.IsPrime) {k : ℕ} (hk : k ≠ 0)
    (hn : (k:𝓞 E) ∈ P) : ∃ a ∈ P, a ∉ P^2 := by
  have hz : P ≠ 0 := by
    intro he
    rw [he,Ideal.zero_eq_bot,Ideal.mem_bot] at hn
    exact hk (Nat.cast_eq_zero.mp hn)
  by_contra! h
  have he : P*P = P*1 := by
    rw [mul_one,← pow_two]
    exact le_antisymm (Ideal.pow_le_self (by decide)) h
  exact hP.ne_top ((mul_left_cancel₀ hz he).trans Ideal.one_eq_top)

end
end ZilberPink.Precision.LineApprox.LocalPacket
