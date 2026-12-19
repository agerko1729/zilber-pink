import ZilberPink.CycloEliminate
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree

/-!
# Pushing a finite plane cover along a monic rational pencil

At every specialization the elimination
polynomial is exactly the product of the
equations at the projected roots with their
multiplicities.
-/

namespace ZilberPink.CycloSpecialization

open Polynomial
noncomputable section
open scoped NumberField

variable {E : CoeffField} {Q R : Polynomial E} {F : Polynomial (Polynomial E)}

def pencil (Q R : Polynomial E) := Q.map C - C X * R.map C

def equation (Q R : Polynomial E) (t : ℂ) : Polynomial ℂ :=
  Q.map (algebraMap E ℂ) - C t * R.map (algebraMap E ℂ)

theorem at_pencil (Q R : Polynomial E) (t : ℂ) : atValue (pencil Q R) t = equation Q R t := by
  have h : (eval₂RingHom (algebraMap E ℂ) t).comp C = algebraMap E ℂ := by ext; simp
  simp only [atValue,pencil,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_map,h]
  change _-C (X.eval₂ (algebraMap E ℂ) t)*_ = _
  rw [eval₂_X]
  rfl

theorem equation_root (Q R : Polynomial E) (x t : ℂ) :
    (equation Q R t).eval x = 0 ↔ R.eval₂ (algebraMap E ℂ) x*t=Q.eval₂ (algebraMap E ℂ) x := by
  rw [equation,eval_sub,eval_mul,eval_C,eval_map,eval_map,sub_eq_zero,mul_comm,eq_comm]

def push (Q R : Polynomial E) (F : Polynomial (Polynomial E)) : Polynomial (Polynomial E) :=
  ((pencil Q R).map C).resultant (liftTime F) Q.natDegree (liftTime F).natDegree

variable (hq : Q.Monic) (hd : R.natDegree < Q.natDegree)
include hq hd

theorem pencil_degree : IsMonicOfDegree (pencil Q R) Q.natDegree := by
  have h : (C X * R.map C).natDegree < (Q.map C).natDegree := by
    rw [hq.natDegree_map]
    exact ((natDegree_C_mul_le _ _).trans natDegree_map_le).trans_lt hd
  exact ⟨(natDegree_sub_eq_left_of_natDegree_lt h).trans (hq.natDegree_map _),
    (hq.map _).sub_of_left (degree_lt_degree h)⟩

theorem equation_degree (t : ℂ) : IsMonicOfDegree (equation Q R t) Q.natDegree := by
  have h := pencil_degree hq hd
  rw [← at_pencil]
  exact ⟨(h.monic.natDegree_map _).trans h.natDegree_eq,h.monic.map _⟩

theorem push_product (F : Polynomial (Polynomial E)) (t : ℂ) :
    atValue (push Q R F) t = ((equation Q R t).roots.map (atValue F)).prod := by
  apply Polynomial.funext
  intro y
  let φ := value (E:=E) t y
  let f := equation Q R t
  have he : ((pencil Q R).map C).map φ = f := by
    rw [Polynomial.map_map,show φ.comp C = eval₂RingHom (algebraMap E ℂ) t by ext <;> simp [φ,value]]
    exact at_pencil _ _ _
  have hf := equation_degree hq hd t
  change φ (push Q R F) = _
  rw [push,← resultant_map_map,he,← hf.natDegree_eq,resultant_eq_prod_eval _ _ _ natDegree_map_le
    (IsAlgClosed.splits _),hf.monic.leadingCoeff,one_pow,one_mul,eval_multiset_prod,Multiset.map_map]
  congr 1
  exact Multiset.map_congr rfl (fun x _ => liftTime_eval F t y x)

theorem push_root (F : Polynomial (Polynomial E)) (y t : ℂ) :
    (atValue (push Q R F) t).eval y = 0 ↔ ∃ x, (equation Q R t).eval x = 0 ∧ (atValue F x).eval y = 0 := by
  rw [push_product hq hd,eval_multiset_prod,Multiset.map_map,Multiset.prod_eq_zero_iff,Multiset.mem_map]
  simp only [mem_roots (equation_degree hq hd t).monic.ne_zero,IsRoot.def,Function.comp_apply]

end
end ZilberPink.CycloSpecialization
