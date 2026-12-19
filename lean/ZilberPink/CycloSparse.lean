import ZilberPink.CycloVariance
import ZilberPink.CycloPrime

/-!
# A sparse integral expression at prime conductor

This elementary prime-conductor estimate is
a special case of the length method for
cyclotomic integers.
-/

namespace ZilberPink.CycloSpecialization

open Polynomial
noncomputable section
open scoped NumberField

abbrev CoeffField := IntermediateField ℚ ℂ

def powers (E : CoeffField) (ζ : ℂ) (s : Finset ℕ) : Submodule E ℂ :=
  Submodule.span E ((fun i : ℕ => ζ^i) '' s)

theorem powers_mem {E : CoeffField} {ζ : ℂ} {s : Finset ℕ} {i : ℕ} (h : i ∈ s) :
    ζ^i ∈ powers E ζ s := Submodule.subset_span ⟨i,h,rfl⟩

theorem powers_mono {E : CoeffField} {ζ : ℂ} {s t : Finset ℕ} (h : s ⊆ t) :
    powers E ζ s ≤ powers E ζ t := Submodule.span_mono (Set.image_mono h)

variable {p : ℕ} {ζ : ℂ} (hp : Nat.Prime p) (hζ : IsPrimitiveRoot ζ p)
include hp hζ

theorem sparse (E : CoeffField) {x : ℂ} (hx : x ∈ field ζ) (hi : IsIntegral ℤ x)
    {M : ℝ} (hM : ∀ σ : ℂ ≃+* ℂ, ‖σ x‖ ≤ M) :
    ∃ s : Finset ℕ, (s.card:ℝ) ≤ 4*M^2 ∧ x ∈ powers E ζ s := by
  classical
  obtain ⟨a,ha⟩ := prime_coordinates hp hζ hx hi
  have hs (i : Fin p) (hi : (i:ℕ) ≠ 0) : ‖spectrum ζ (fun j => a j) i‖ ≤ M := by
    have hc : Nat.Coprime i p := (hp.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hi) i.isLt)).symm
    obtain ⟨σ,hσ⟩ := aut_prime hp hζ (hζ.pow_of_coprime _ hc)
    have he : σ x = spectrum ζ (fun j => a j) i := by
      rw [← ha,map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul,map_intCast,map_pow,hσ,pow_right_comm]
      simp
    rw [← he]
    exact hM σ
  obtain ⟨c,hc⟩ := variance hζ hp.pos a hs
  let s := Finset.univ.filter (fun j => a j ≠ c)
  let t := s.image Fin.val
  have ht : (t.card:ℝ) ≤ s.card := Nat.cast_le.mpr Finset.card_image_le
  refine ⟨t,ht.trans hc,?_⟩
  have he : ∑ j : Fin p, ((a j:ℂ)-c)*ζ^(j:ℕ) = x := by
    simp only [sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum,
      sum_pow_zero hζ.pow_eq_one (hζ.ne_one hp.one_lt),mul_zero,sub_zero,ha]
  rw [← he]
  refine Submodule.sum_mem _ (fun j _ => ?_)
  rcases eq_or_ne (a j) c with h|h
  · simp [h]
  have hj : (j:ℕ) ∈ t := Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩
  simpa [Algebra.smul_def] using (powers E ζ t).smul_mem ((a j:E)-c) (powers_mem hj)

end
end ZilberPink.CycloSpecialization
