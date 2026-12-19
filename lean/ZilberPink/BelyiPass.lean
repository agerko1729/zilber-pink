import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-!
# Polynomial images with all critical values included
-/

namespace ZilberPink.Belyi

open Function Set Polynomial
noncomputable section

abbrev Poly := Polynomial ℚ

def value (p : Poly) (x : ℂ) : ℂ := aeval x p

def values (p : Poly) (S : Set ℂ) : Set ℂ :=
  value p '' (S ∪ {x | value p.derivative x = 0})

def Pass (p : Poly) (S T : Set ℂ) : Prop := 0 < p.natDegree ∧ values p S ⊆ T

variable {p q : Poly} {S T U : Set ℂ}

theorem Pass.mem (h : Pass p S T) {x : ℂ} (hx : x ∈ S ∨ value p.derivative x = 0) :
    value p x ∈ T := h.2 ⟨x,hx,rfl⟩

theorem Pass.mono (h : Pass p S T) (hs : U ⊆ S) : Pass p U T :=
  ⟨h.1,(image_mono (union_subset_union_left _ hs)).trans h.2⟩

theorem identity (h : S ⊆ T) : Pass X S T := by
  refine ⟨by simp,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  simpa [value] using h (by simpa [value] using hx)

theorem Pass.comp (h : Pass p S T) (k : Pass q T U) : Pass (q.comp p) S U := by
  refine ⟨by rw [natDegree_comp]; exact Nat.mul_pos k.1 h.1,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  rw [value,aeval_comp]
  apply k.mem
  rcases hx with hx | hx
  · exact Or.inl (h.mem (Or.inl hx))
  change aeval x (q.comp p).derivative = 0 at hx
  rw [derivative_comp,map_mul,aeval_comp,mul_eq_zero] at hx
  exact hx.imp_left (fun he => h.mem (Or.inr he))

theorem derivative_ne (h : 0 < p.natDegree) : p.derivative ≠ 0 :=
  fun he => h.ne' (natDegree_eq_zero_of_derivative_eq_zero he)

theorem finite_values (h : 0 < p.natDegree) (hs : S.Finite) : (values p S).Finite := by
  have he : {x | value p.derivative x = 0} = p.derivative.rootSet ℂ := by
    ext x
    exact (mem_rootSet_of_ne (derivative_ne h)).symm
  rw [values,he]
  exact (hs.union (rootSet_finite _ _)).image _

end
end ZilberPink.Belyi
