import ZilberPink.CycloSparse
import Mathlib.Algebra.Polynomial.OfFn

/-!
# Lifting compressed values to polynomials of small degree
-/

namespace ZilberPink.CycloSpecialization

open Polynomial
noncomputable section
open scoped NumberField

variable {E : CoeffField} {n : ℕ} {ζ ξ : ℂ}

theorem degree_lower [NumberField E] {p : ℕ} (hp : Nat.Prime p) (hξ : IsPrimitiveRoot ξ p) :
    p-1 ≤ Module.finrank ℚ E * (minpoly E ξ).natDegree := by
  let F := IntermediateField.adjoin E {ξ}
  let a : F := IntermediateField.AdjoinSimple.gen E ξ
  have hi : IsIntegral E ξ := (hξ.isIntegral hp.pos).tower_top
  letI : FiniteDimensional E F := IntermediateField.adjoin.finiteDimensional hi
  letI : NumberField F := NumberField.of_module_finite E F
  have he : minpoly ℚ ξ = minpoly ℚ a := minpoly.algebraMap_eq (algebraMap F ℂ).injective a
  rw [← degree_prime hp hξ,he,← IntermediateField.adjoin.finrank hi,Module.finrank_mul_finrank]
  exact minpoly.natDegree_le a

theorem bounded_eval_inj {f g : Polynomial E} (hf : f.natDegree ≤ n) (hg : g.natDegree ≤ n)
    (hi : n < (minpoly E ξ).natDegree)
    (he : f.eval₂ (algebraMap E ℂ) ξ = g.eval₂ (algebraMap E ℂ) ξ) : f = g := by
  by_contra h
  have hz : aeval ξ (f-g) = 0 := by rw [aeval_def,eval₂_sub,he,sub_self]
  exact hi.not_ge ((natDegree_le_of_dvd (minpoly.dvd E ξ hz) (sub_ne_zero.mpr h)).trans
    ((natDegree_sub_le _ _).trans (max_le hf hg)))

theorem scaled_value {S : Finset ℕ} (h : ∀ i ∈ S, ∃ j ≤ 2*n, ξ^n*ζ^i = ξ^j)
    {x : ℂ} (hx : x ∈ powers E ζ S) :
    ∃ f : Polynomial E, f.natDegree ≤ 2*n ∧ f.eval₂ (algebraMap E ℂ) ξ = ξ^n*x := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,hi,rfl⟩ := hx
    obtain ⟨j,hj,he⟩ := h i hi
    exact ⟨X^j,by rwa [natDegree_X_pow],by rw [eval₂_pow,eval₂_X,he]⟩
  | zero => exact ⟨0,by simp,by simp⟩
  | add x y _ _ ih ih' =>
    obtain ⟨f,hf,he⟩ := ih
    obtain ⟨g,hg,he'⟩ := ih'
    exact ⟨f+g,(natDegree_add_le _ _).trans (max_le hf hg),by rw [eval₂_add,he,he',mul_add]⟩
  | smul a x _ ih =>
    obtain ⟨f,hf,he⟩ := ih
    exact ⟨C a*f,(natDegree_C_mul_le _ _).trans hf,by rw [eval₂_mul,eval₂_C,he,Algebra.smul_def,mul_left_comm]⟩

def atValue (F : Polynomial (Polynomial E)) (z : ℂ) := F.map (eval₂RingHom (algebraMap E ℂ) z)

def Width (n : ℕ) (F : Polynomial (Polynomial E)) : Prop := ∀ i, (F.coeff i).natDegree ≤ n

theorem scaled_factor {S : Finset ℕ} (h : ∀ i ∈ S, ∃ j ≤ 2*n, ξ^n*ζ^i = ξ^j)
    {f : Polynomial ℂ} (hf : ∀ i, f.coeff i ∈ powers E ζ S) :
    ∃ F : Polynomial (Polynomial E), F.natDegree ≤ f.natDegree ∧ Width (2*n) F ∧
      atValue F ξ = C (ξ^n)*f := by
  choose g hd he using fun i => scaled_value h (hf i)
  let m := f.natDegree+1
  let F := ofFn m (fun i : Fin m => g i)
  have hd' : F.natDegree ≤ f.natDegree := Nat.le_of_lt_succ (ofFn_natDegree_lt (by omega) _)
  have he' (i : ℕ) (hi : i < m) : F.coeff i = g i := ofFn_coeff_eq_val_of_lt _ hi
  refine ⟨F,hd',fun i => ?_,?_⟩
  · rcases lt_or_ge i m with hi|hi
    · rw [he' i hi]; exact hd i
    rw [coeff_eq_zero_of_natDegree_lt (by omega : F.natDegree < i),natDegree_zero]
    omega
  ext i
  rw [atValue,coeff_map,coeff_C_mul]
  rcases lt_or_ge i m with hi|hi
  · rw [he' i hi]; exact he i
  rw [coeff_eq_zero_of_natDegree_lt (by omega : F.natDegree < i),map_zero,
    coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < i),mul_zero]

end
end ZilberPink.CycloSpecialization
