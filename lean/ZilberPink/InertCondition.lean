import ZilberPink.InertFiber
import ZilberPink.InertShear
import Mathlib.NumberTheory.NumberField.Ideal.Basic

/-!
# An irreducible reduced fiber admits a transverse primitive coordinate

If the first coefficient vanishes at the closed
point, shearing adds the derivative of the
separable fiber polynomial.
-/

namespace ZilberPink.Precision.LineApprox.LocalPacket.Plane

open Polynomial
noncomputable section
open scoped NumberField

open Separation

variable {E : CoeffField} {P : Ideal (𝓞 E)} {F : Polynomial (Polynomial (𝓞 E))} {d : ℕ}

structure Inert (P : Ideal (𝓞 E)) (F : Polynomial (Polynomial (𝓞 E))) (d : ℕ) : Prop where
  pos : 0 < d
  degree : ∀ x : ℂ, (fiber (base E) F x).Monic ∧ (fiber (base E) F x).natDegree = d
  residue : Irreducible ((F.coeff 0).map (Ideal.Quotient.mk P))

variable (h : Inert P F d)
include h

theorem Inert.sheared : Inert P (shear F) d := by
  refine ⟨h.pos,fun x => ?_,by rw [shear_zero]; exact h.residue⟩
  rw [shear_fiber]
  obtain ⟨hm,hd⟩ := h.degree x
  exact ⟨hm.comp (monic_X_add_C x) (by simp),by rw [natDegree_comp,natDegree_X_add_C,mul_one,hd]⟩

private theorem Inert.monic_zero : (F.coeff 0).Monic := by
  have he : fiber (base E) F 0 = (F.coeff 0).map (base E) := by
    unfold fiber
    rw [C_0,← eval_map,← coeff_zero_eq_eval_zero,coeff_map]
    rfl
  have hm := (h.degree 0).1
  rw [he] at hm
  have hi : Function.Injective (base E) := fun x y he => Subtype.ext (Subtype.ext he)
  apply hi
  rw [← leadingCoeff_map_of_injective hi,map_one]
  exact hm

private theorem Inert.transverse (hP : P.IsMaximal)
    (ht : ¬ (F.coeff 0).map (Ideal.Quotient.mk P) ∣ (F.coeff 1).map (Ideal.Quotient.mk P)) :
    PrimeFiber P F d := by
  letI := hP
  letI := Ideal.Quotient.field P
  refine ⟨h.pos,h.degree,F.coeff 0,1,F.divX,1,?_,h.monic_zero,h.residue.prime,?_,by simp⟩
  · rw [mul_one,X_mul_divX_add]
  · simpa [coeff_divX] using ht

theorem Inert.primeFiber [NumberField E] (hP : P.IsMaximal) :
    PrimeFiber P F d ∨ PrimeFiber P (shear F) d := by
  letI := hP
  letI := Ideal.Quotient.field P
  let φ := Ideal.Quotient.mk P
  let q := (F.coeff 0).map φ
  by_cases ht : q ∣ (F.coeff 1).map φ
  · right
    apply h.sheared.transverse hP
    rw [shear_zero,shear_one,Polynomial.map_add,← derivative_map]
    intro he
    have hh : q ∣ q.derivative := by
      simpa only [φ,q,add_sub_cancel_left] using dvd_sub he ht
    have hq : Irreducible q := h.residue
    have hs : IsCoprime q q.derivative := PerfectField.separable_of_irreducible hq
    exact hq.not_isUnit (hs.isUnit_of_dvd hh)
  · exact Or.inl (h.transverse hP ht)

end
end ZilberPink.Precision.LineApprox.LocalPacket.Plane
