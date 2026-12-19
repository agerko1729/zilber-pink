import ZilberPink.CycloIntegral
import ZilberPink.CycloBounds

/-!
# A uniform support bound for specialized factors

The bound depends on the given polynomial and
number field. It is independent of the prime.
-/

namespace ZilberPink.CycloSpecialization

open Polynomial
noncomputable section
open scoped NumberField

variable {E : CoeffField} [NumberField E] {F : Polynomial (Polynomial E)} (P : Primitive E)

theorem Primitive.factor_support (hm : F.Monic) (hd : 0 < F.natDegree) :
    ∃ b : ℕ, ∀ {p : ℕ} {ζ : ℂ}, Nat.Prime p → IsPrimitiveRoot ζ p →
      ∀ {g h : Polynomial ℂ}, g.Monic → h.Monic → g*h = atValue F ζ →
        (∀ i, g.coeff i ∈ P.extend (field ζ)) →
          ∃ S : Finset ℕ, S.card ≤ b ∧ ∀ i, g.coeff i ∈ powers E ζ S := by
  obtain ⟨d,hd',hD⟩ := exists_denominator F
  obtain ⟨A,hA,hbound⟩ := bounded_factors F
  let B := 1+‖(d:ℂ)‖
  have hB : 1 ≤ B := le_add_of_nonneg_right (norm_nonneg _)
  obtain ⟨b,hb⟩ := P.uniform_sparse (A*B^F.natDegree)
  refine ⟨(F.natDegree+1)*b,?_⟩
  intro p ζ hp hζ g h hg hh he hx
  have hm' : (atValue F ζ).Monic := hm.map _
  have he' : (atValue F ζ).natDegree = F.natDegree := hm.natDegree_map _
  have hdeg : g.natDegree ≤ F.natDegree := by rw [← he',← he,natDegree_mul hg.ne_zero hh.ne_zero]; omega
  have hdiv : g ∣ atValue F ζ := ⟨h,he.symm⟩
  have haux (i : ℕ) : ∃ S : Finset ℕ, S.card ≤ b ∧ g.coeff i ∈ powers E ζ S := by
    let n := g.natDegree-i
    let v := g.coeff i * (d:ℂ)^n
    have hI : IsIntegral ℤ v := integral_factor hm' (by omega) hd' (hD ζ (hζ.isIntegral hp.pos)) hg hdiv i
    let J := P.extend (field ζ)
    have hv : v ∈ J := J.mul_mem (hx i) (J.toSubalgebra.pow_mem (J.intCast_mem d) n)
    have hu (σ : ℂ ≃+* ℂ) : ‖σ v‖ ≤ A*B^F.natDegree := by
      unfold v
      rw [map_mul,map_pow,map_intCast,norm_mul,norm_pow]
      refine mul_le_mul (hbound hp hζ hg hh he i σ) ?_ (by positivity) hA
      exact (pow_le_pow_left₀ (norm_nonneg _) (show ‖(d:ℂ)‖ ≤ B by unfold B; linarith) _).trans
        (pow_le_pow_right₀ hB ((Nat.sub_le _ _).trans hdeg))
    obtain ⟨S,hS,hv⟩ := hb hp hζ hv hI hu
    have he : (((d:E)^n)⁻¹) • v = g.coeff i := by
      rw [Algebra.smul_def,map_inv₀,map_pow,map_intCast]
      unfold v
      rw [mul_left_comm,inv_mul_cancel₀ (pow_ne_zero _ (Int.cast_ne_zero.mpr hd')),mul_one]
    exact ⟨S,hS,he ▸ (powers E ζ S).smul_mem _ hv⟩
  obtain ⟨S,hS,hg⟩ := common_support (fun i : Fin (F.natDegree+1) => haux i)
  refine ⟨S,by simpa only [Fintype.card_fin] using hS,fun i => ?_⟩
  rcases lt_or_ge i (F.natDegree+1) with hi|hi
  · exact hg ⟨i,hi⟩
  rw [coeff_eq_zero_of_natDegree_lt (by omega : g.natDegree < i)]
  exact Submodule.zero_mem _

end
end ZilberPink.CycloSpecialization
