import ZilberPink.TannakianAnnihilator
import ZilberPink.SemisimpleTrace

/-!
# In characteristic zero, the vanishing of all power traces detects nilpotence
-/

namespace ZilberPink.Tannakian

open Arithmetic Polynomial
noncomputable section

variable {K : Type} [Field K] {r : ℕ}

private theorem stable_power (A : Square K r) :
    ∃ (n : ℕ) (p : Polynomial K), 0 < n ∧ A^n * (A^n * aeval A p) = A^n := by
  let U := fun n : ℕ => ((LinearMap.mulLeft K (A^n)).comp (aeval A : Polynomial K →ₐ[K] _).toLinearMap).range
  classical
  have hx : ∃ d, ∃ n : ℕ, 0 < n ∧ Module.finrank K (U n) = d := ⟨_,1,zero_lt_one,rfl⟩
  obtain ⟨n,hn,he⟩ := Nat.find_spec hx
  have hi : U (n+n) ≤ U n := by
    rintro _ ⟨p,rfl⟩
    refine ⟨X^n*p,?_⟩
    change A^n * aeval A (X^n*p) = A^(n+n) * aeval A p
    rw [map_mul,map_pow,aeval_X,pow_add,mul_assoc]
  have hd : Module.finrank K (U n) ≤ Module.finrank K (U (n+n)) :=
    he.le.trans (Nat.find_min' hx ⟨n+n,add_pos hn hn,rfl⟩)
  have hm : A^n ∈ U (n+n) := by
    rw [Submodule.eq_of_le_of_finrank_le hi hd]
    refine ⟨1,?_⟩
    change A^n * aeval A (1 : Polynomial K) = _
    rw [map_one,mul_one]
  obtain ⟨p,hp⟩ := hm
  change A^(n+n) * aeval A p = A^n at hp
  rw [pow_add,mul_assoc] at hp
  exact ⟨n,p,hn,hp⟩

theorem pow_eq_zero_of_power_traces [CharZero K] (A : Square K r)
    (ht : ∀ n : ℕ, 0 < n → (A^n).trace = 0) : A^r = 0 := by
  obtain ⟨n,p,hn,hp⟩ := stable_power A
  have hc : aeval A p * A^n = A^n * aeval A p := by
    rw [← show aeval A (X^n : Polynomial K) = A^n by rw [map_pow,aeval_X],← map_mul,← map_mul,mul_comm p]
  let E := A^n * aeval A p
  have he : IsIdempotentElem E := by
    change (A^n * aeval A p) * (A^n * aeval A p) = _
    rw [← mul_assoc,mul_assoc (A^n) _ (A^n),hc,hp]
  have hz (q : Polynomial K) : (A^n * aeval A q).trace = 0 := by
    induction q using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add,mul_add,Matrix.trace_add,hp,hq,add_zero]
    | monomial m c =>
      rw [aeval_monomial,← Algebra.smul_def,mul_smul_comm,Matrix.trace_smul,← pow_add,ht _ (by omega),smul_zero]
  have ht' : LinearMap.trace K (Fin r → K) (Matrix.toLinAlgEquiv' E) = 0 :=
    (Matrix.trace_toLin'_eq E).trans (hz p)
  have hproj := (LinearMap.isProj_range_iff_isIdempotentElem _).mpr (he.map Matrix.toLinAlgEquiv')
  rw [hproj.trace,Nat.cast_eq_zero] at ht'
  have hE : E = 0 := Matrix.toLinAlgEquiv'.injective (by
    rw [map_zero]
    exact LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp ht'))
  have hnil : IsNilpotent A := ⟨n,by rw [← hp,show A^n * aeval A p = 0 from hE,mul_zero]⟩
  have hchar := sub_eq_zero.mp (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hnil).eq_zero
  simpa only [hchar,Fintype.card_fin,map_pow,aeval_X] using A.aeval_self_charpoly

end
end ZilberPink.Tannakian
