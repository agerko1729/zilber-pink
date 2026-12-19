import ZilberPink.BBTSquareNodes
import ZilberPink.CMShiftExactLocus
import ZilberPink.IsogenyHeightIndex
import Mathlib.NumberTheory.Real.Irrational

/-!
# Conjugation and rational matching at the shifted singular values
-/

namespace ZilberPink.Legendre.ShiftPlane

open Coordinates Set
noncomputable section

theorem exists_flip : ∃ σ : ℂ ≃+* ℂ, σ d = -d := by
  have hn : ¬ ∀ σ : ℂ ≃+* ℂ, σ (Real.sqrt 2 : ℂ) = (Real.sqrt 2 : ℂ) := by
    intro h
    obtain ⟨q,hq⟩ := rational_of_fixed h
    exact irrational_sqrt_two.ne_rat q (by exact_mod_cast hq.symm)
  push Not at hn
  obtain ⟨σ,hσ⟩ := hn
  refine ⟨σ,?_⟩
  have he : (σ d)^2 = d^2 := by rw [← map_pow,d_sq,map_div₀,map_ofNat,map_ofNat]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h | h
  · unfold d at h
    rw [map_mul,map_div₀,map_ofNat,map_ofNat] at h
    exact (hσ (mul_left_cancel₀ (by norm_num) h)).elim
  exact h

theorem nodes_conjugate {p : Vec 2} (hp : p ∈ nodes) : ∃ σ : ℂ ≃+* ℂ, σ (p 0) = p 1 := by
  obtain ⟨σ,hσ⟩ := exists_flip
  refine ⟨σ,?_⟩
  rw [nodes_eq] at hp
  rcases hp with rfl | rfl | rfl
  · simp [diagonal_eq,map_ofNat]
  · simp [plus,pack,hσ,sub_eq_add_neg,map_ofNat]
  · simp [minus,pack,hσ,sub_eq_add_neg,map_ofNat]

variable {x y : ℂ}

theorem exceptional_of_conjugate (hx : x ∈ exceptional) (hy : y ∉ twice)
    {σ : ℂ ≃+* ℂ} (he : σ (jInvariant x) = jInvariant y) : y ∈ exceptional := by
  have hy' : y ≠ 0 ∧ y ≠ 1 := by simpa [twice] using hy
  have hh := exceptional_stable hx σ
  rw [exceptional_iff_singular_modulus hy'.1 hy'.2,← he,map_jInvariant]
  exact (exceptional_iff_singular_modulus hh.1 hh.2.1).mp hh

theorem nodes_nonexceptional (hx : x ∉ twice) (hy : y ∉ twice) (h : y = x-1)
    (hp : ![jInvariant x,jInvariant y] ∈ nodes) : x ∉ exceptional ∧ y ∉ exceptional := by
  obtain ⟨σ,hσ⟩ := nodes_conjugate hp
  change σ (jInvariant x) = jInvariant y at hσ
  constructor
  · intro he
    exact shifted_not_exceptional he (h ▸ exceptional_of_conjugate he hy hσ)
  intro he
  have he' := exceptional_of_conjugate he hx (σ.symm_apply_eq.mpr hσ.symm)
  exact shifted_not_exceptional he' (h ▸ he)

theorem periodMatch_of_eq (hx : x ∉ twice) (hy : y ∉ twice) (he : jInvariant x = jInvariant y) :
    PeriodMatch x y := by
  rw [IsogenyHeight.periodMatch_iff_correspondence hx hy,← he,
    ← IsogenyHeight.periodMatch_iff_correspondence hx hx]
  refine ⟨1,?_⟩
  simp [Matches]

end
end ZilberPink.Legendre.ShiftPlane
