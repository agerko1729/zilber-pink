import ZilberPink.ArithmeticLine
import ZilberPink.YPLine
import ZilberPink.SPRegular
import ZilberPink.SPPower

/-!
# Arithmetic normalizations of a marked affine line

An affine change of complex coordinate can carry the
deleted values to algebraic numbers. Neither the change
of coordinate nor the undeleted marked point needs to be
defined over the algebraic numbers.
-/

namespace ZilberPink.Coordinates.AffineLine

open Set PathCover Function
noncomputable section

structure ArithmeticChart (P : Finset ℂ) where
  scale : ℂ
  shift : ℂ
  nonzero : scale ≠ 0
  algebraic : ∀ z ∈ P, IsAlgebraic ℚ (scale * z + shift)

variable {P : Finset ℂ}

theorem arithmeticChart_of_algebraic (h : ∀ z ∈ P, IsAlgebraic ℚ z) : Nonempty (ArithmeticChart P) :=
  ⟨⟨1,0,one_ne_zero,by simpa using h⟩⟩

theorem arithmeticChart_of_ratios (x y : ℂ) (hne : y ≠ x)
    (h : ∀ z ∈ P, IsAlgebraic ℚ ((z-x)/(y-x))) : Nonempty (ArithmeticChart P) := by
  refine ⟨⟨(y-x)⁻¹,-((y-x)⁻¹*x),inv_ne_zero (sub_ne_zero.mpr hne),fun z hz => ?_⟩⟩
  rw [← sub_eq_add_neg,← mul_sub,← div_eq_inv_mul]
  exact h z hz

theorem arithmeticChart_of_card_le_two (h : P.card ≤ 2) : Nonempty (ArithmeticChart P) := by
  rcases (show P.card = 0 ∨ P.card = 1 ∨ P.card = 2 by omega) with h₀ | h₁ | h₂
  · apply arithmeticChart_of_algebraic
    simp [Finset.card_eq_zero.mp h₀]
  · obtain ⟨x,rfl⟩ := Finset.card_eq_one.mp h₁
    refine ⟨⟨1,-x,one_ne_zero,?_⟩⟩
    simpa using (isAlgebraic_zero : IsAlgebraic ℚ (0 : ℂ))
  obtain ⟨x,y,hne,rfl⟩ := Finset.card_eq_two.mp h₂
  refine arithmeticChart_of_ratios x y hne.symm ?_
  intro z hz
  rcases (Finset.mem_insert.mp hz) with h | h
  · subst z
    simpa using (isAlgebraic_zero : IsAlgebraic ℚ (0 : ℂ))
  rw [Finset.mem_singleton.mp h,div_self (sub_ne_zero.mpr hne.symm)]
  exact isAlgebraic_one

namespace ArithmeticChart

variable (L : ArithmeticChart P)

def transform : ℂ ≃ₜ ℂ where
  toFun z := L.scale * z + L.shift
  invFun z := (z - L.shift) / L.scale
  left_inv z := by
    change (L.scale*z+L.shift-L.shift)/L.scale = z
    rw [add_sub_cancel_right,mul_comm,mul_div_cancel_right₀ _ L.nonzero]
  right_inv z := by
    change L.scale*((z-L.shift)/L.scale)+L.shift = z
    rw [mul_comm,div_mul_cancel₀ _ L.nonzero,sub_add_cancel]
  continuous_toFun := (continuous_const.mul continuous_id).add continuous_const
  continuous_invFun := (continuous_id.sub continuous_const).div_const _

def deleted := P.image L.transform

abbrev target : ModelObj := ⟨Space L.deleted,2,model L.deleted,smooth L.deleted⟩

theorem stable : L.target.M.StableOverAlgebraics := by
  apply stable_of_algebraic
  intro z hz
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hz
  exact L.algebraic t ht

theorem avoids (z : ℂ) : z ∈ punctured P ↔ L.transform z ∈ punctured L.deleted := by
  change z ∉ P ↔ L.transform z ∉ P.image L.transform
  simp only [Finset.mem_image,L.transform.injective.eq_iff,exists_eq_right]

def points : (model P).Points ≃ₜ L.target.M.Points :=
  (classicalLine P).symm.trans ((L.transform.subtype L.avoids).trans (classicalLine L.deleted))

def f : Space P → L.target.X := L.target.M.value ∘ L.points ∘ (model P).point

theorem regular : (model P).RegularInCharts L.target.M L.f := by
  intro x
  refine ⟨univ,0,0,![1,MvPolynomial.C L.scale * MvPolynomial.X 1 + MvPolynomial.C L.shift],
    fun _ => 1,isOpen_univ,mem_univ _,fun y _ => ?_⟩
  have he : coord (L.f y) = L.scale * coord y + L.shift := rfl
  refine ⟨by simp,one_ne_zero,fun j => ?_⟩
  fin_cases j <;> simp [he]

end ArithmeticChart
end
end ZilberPink.Coordinates.AffineLine
