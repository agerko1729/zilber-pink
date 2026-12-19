import ZilberPink.CycloScaled
import Mathlib.Algebra.Polynomial.Taylor

/-!
# Separating the values on finitely many fibers by a rational shear
-/

namespace ZilberPink.CycloSpecialization

open Polynomial
noncomputable section
open scoped NumberField

variable {E : CoeffField} {F : Polynomial (Polynomial E)}

def shift (F : Polynomial (Polynomial E)) (b : ℕ) := F.comp (X+C (C (b:E)*X))

theorem shift_irreducible (hi : Irreducible F) (b : ℕ) : Irreducible (shift F b) :=
  hi.map (taylorEquiv (C (b:E)*X))

theorem shift_monic (hf : F.Monic) (b : ℕ) : (shift F b).Monic := hf.comp_X_add_C _

theorem shift_degree (F : Polynomial (Polynomial E)) (b : ℕ) : (shift F b).natDegree = F.natDegree :=
  natDegree_taylor F _

theorem shift_value (F : Polynomial (Polynomial E)) (b : ℕ) (x : ℂ) :
    atValue (shift F b) x = (atValue F x).comp (X+C ((b:ℂ)*x)) := by
  simp [atValue,shift,map_comp]

theorem shift_eval (F : Polynomial (Polynomial E)) (b : ℕ) (x y : ℂ) :
    (atValue (shift F b) x).eval y = (atValue F x).eval (y + b*x) := by
  rw [shift_value,eval_comp,eval_add,eval_X,eval_C]

theorem shift_separable (b : ℕ) {x : ℂ} (h : (atValue F x).Separable) :
    (atValue (shift F b) x).Separable := by
  let r := X+C ((b:ℂ)*x)
  rw [shift_value]
  change IsCoprime _ _ at h ⊢
  rw [derivative_comp,derivative_add,derivative_X,derivative_C,add_zero,one_mul]
  exact h.map (compRingHom r)

theorem exists_shear (hf : F.Monic) (S : Finset ℂ) : ∃ b : ℕ, ∀ x ∈ S, ∀ z ∈ S, x ≠ z →
    ∀ y, (atValue (shift F b) x).eval y = 0 → (atValue (shift F b) z).eval y ≠ 0 := by
  classical
  let T := S.biUnion fun x => (atValue F x).roots.toFinset
  let V := S.biUnion fun x => S.biUnion fun z => T.biUnion fun y => T.image fun v => (y-v)/(x-z)
  obtain ⟨B,hB⟩ := (V.image (fun x => ‖x‖)).finite_toSet.bddAbove
  obtain ⟨b,hb⟩ := exists_nat_gt B
  refine ⟨b,fun x hx z hz hne y hy hv => ?_⟩
  have h (t : ℂ) (ht : t ∈ S) (he : (atValue (shift F b) t).eval y = 0) : y+b*t ∈ T := by
    rw [shift_eval] at he
    exact Finset.mem_biUnion.mpr ⟨t,ht,Multiset.mem_toFinset.mpr ((mem_roots (hf.map _).ne_zero).mpr he)⟩
  have he : (y+(b:ℂ)*x-(y+b*z))/(x-z) = b := by
    apply (div_eq_iff (sub_ne_zero.mpr hne)).mpr
    ring
  have hi : (b:ℂ) ∈ V := Finset.mem_biUnion.mpr ⟨x,hx,Finset.mem_biUnion.mpr ⟨z,hz,
    Finset.mem_biUnion.mpr ⟨_,h x hx hy,Finset.mem_image.mpr ⟨_,h z hz hv,he⟩⟩⟩⟩
  exact hb.not_ge (hB (Finset.mem_image.mpr ⟨(b:ℂ),hi,Complex.norm_natCast _⟩))

end
end ZilberPink.CycloSpecialization
