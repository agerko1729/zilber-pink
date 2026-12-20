import Mathlib.NumberTheory.NumberField.House

/-!
# Counting bounded integral values in a varying number field

Quantize the real and imaginary parts of every complex embedding.
Algebraic integers with the same codes must coincide. The count
depends only on the degree, even when the field varies.
-/

namespace ZilberPink.RatioLog

open NumberField
open scoped NumberField
noncomputable section

private def digit (x : ℝ) := ⌊2*x⌋

private theorem digit_near {x y : ℝ} (h : digit x = digit y) : |x-y| < 1/2 := by
  have h₁ := Int.floor_le (2*x)
  have h₂ := Int.floor_le (2*y)
  have h₃ := Int.lt_floor_add_one (2*x)
  have h₄ := Int.lt_floor_add_one (2*y)
  unfold digit at h
  rw [h] at h₁ h₃
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

private def codes (B : ℕ) := Finset.Icc (-2*(B:ℤ)) (2*(B:ℤ))

private theorem mem_codes {B : ℕ} {x : ℝ} (h : |x| ≤ B) : digit x ∈ codes B := by
  rcases abs_le.mp h with ⟨h,h'⟩
  simp only [codes,Finset.mem_Icc,digit]
  constructor
  · apply Int.le_floor.mpr
    push_cast
    linarith
  apply Int.cast_le (R:=ℝ) |>.mp
  push_cast
  linarith [Int.floor_le (2*x)]

private theorem card_codes (B : ℕ) : (codes B).card = 4*B+1 := by
  rw [codes,Int.card_Icc]
  omega

variable {K : Type} [Field K] [NumberField K]

private theorem code_ext {x y : K} (hx : IsIntegral ℤ x) (hy : IsIntegral ℤ y)
    (hr : ∀ σ : K →+* ℂ, digit (σ x).re = digit (σ y).re)
    (hi : ∀ σ : K →+* ℂ, digit (σ x).im = digit (σ y).im) : x = y := by
  by_contra h
  let z : 𝓞 K := ⟨x-y,hx.sub hy⟩
  obtain ⟨σ,hσ⟩ := exists_conjugate_one_le_norm (show z ≠ 0 by
    exact fun he => h (sub_eq_zero.mp (congrArg Subtype.val he)))
  change 1 ≤ ‖σ (x-y)‖ at hσ
  rw [map_sub] at hσ
  have hh := Complex.norm_le_abs_re_add_abs_im (σ x - σ y)
  rw [Complex.sub_re,Complex.sub_im] at hh
  linarith [digit_near (hr σ),digit_near (hi σ)]

theorem pigeon {X I : Type} [Fintype X] [Fintype I] (f : X → I → K) (B : ℕ)
    (hi : ∀ x i, IsIntegral ℤ (f x i)) (hb : ∀ x i (σ : K →+* ℂ), ‖σ (f x i)‖ ≤ B)
    (hc : (4*B+1)^(2*Module.finrank ℚ K * Fintype.card I) < Fintype.card X) :
    ∃ x y, x ≠ y ∧ f x = f y := by
  classical
  let g : X → I → (K →+* ℂ) → (↥(codes B) × ↥(codes B)) := fun x i σ =>
    (⟨digit (σ (f x i)).re,mem_codes ((Complex.abs_re_le_norm _).trans (hb x i σ))⟩,
     ⟨digit (σ (f x i)).im,mem_codes ((Complex.abs_im_le_norm _).trans (hb x i σ))⟩)
  by_contra! hn
  have hg : Function.Injective g := by
    intro x y h
    by_contra hxy
    apply hn x y hxy
    funext i
    have hs (σ : K →+* ℂ) := congrFun (congrFun h i) σ
    exact code_ext (hi x i) (hi y i) (fun σ => congrArg (fun z => z.1.val) (hs σ))
      (fun σ => congrArg (fun z => z.2.val) (hs σ))
  have ht := Fintype.card_le_of_injective g hg
  rw [Fintype.card_fun,Fintype.card_fun,Fintype.card_prod,Fintype.card_coe,card_codes,
    Embeddings.card,← pow_two,← pow_mul,← pow_mul,← mul_assoc] at ht
  exact hc.not_ge ht

end
end ZilberPink.RatioLog
