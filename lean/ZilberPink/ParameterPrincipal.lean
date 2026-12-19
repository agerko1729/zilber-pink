import ZilberPink.ParameterIdeal

/-!
# Equations of the root graph in the affine chart
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

open Separation Polynomial
namespace Equation

namespace System
open Coordinates PathCover
variable {P : Finset ℂ} {n : ℕ} (S : System P n) (b : S.graph)

def cut (n : ℕ) (P : Finset ℂ) : PrimeChart.Pol (n+1) :=
  ∏ t ∈ P, (MvPolynomial.X 0 - MvPolynomial.C t)

theorem cut_ne_zero (v : Vec (n+1)) : MvPolynomial.eval v (cut n P) ≠ 0 ↔ v 0 ∉ P := by
  simp [cut,Finset.prod_eq_zero_iff,sub_eq_zero]

def relation (i : Fin n) : PrimeChart.Pol (n+1) :=
  (S.p i).eval₂ (eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)) (MvPolynomial.X i.succ)

theorem eval_relation (i : Fin n) (v : Vec (n+1)) :
    MvPolynomial.eval v (S.relation i) = (S.p i).eval₂ (evalRingHom (v 0)) (v i.succ) := by
  have he : (MvPolynomial.eval v).comp (eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)) =
      evalRingHom (v 0) := by
    ext <;> simp
  rw [relation,hom_eval₂,he,MvPolynomial.eval_X]

def principal : Set (Vec (n+1)) :=
  {v | v ∈ PrimeChart.locus (S.componentPrime b) ∧ MvPolynomial.eval v (cut n P) ≠ 0}

theorem position_mem (x : S.Curve b) : S.position b x ∈ S.principal b :=
  ⟨fun p hp => (S.in_ideal b p).mp hp x,(cut_ne_zero _).mpr (S.toLine b x).property⟩

theorem relation_mem (i : Fin n) : S.relation i ∈ S.ideal b := by
  rw [in_ideal]
  intro x
  rw [eval_relation]
  exact (S.mem_roots _ _ _).mp (x.val.property i)

def recover (v : S.principal b) : S.graph :=
  ⟨(⟨v.val 0,(cut_ne_zero _).mp v.property.2⟩,Fin.tail v.val),by
    intro i
    apply (S.mem_roots _ _ _).mpr
    exact (S.eval_relation i v.val).symm.trans (v.property.1 _ (S.relation_mem b i))⟩

theorem continuous_recover : Continuous (S.recover b) := by
  unfold recover
  apply Continuous.subtype_mk
  exact (((continuous_apply _).comp continuous_subtype_val).subtype_mk _).prodMk
    (continuous_pi fun i => (continuous_apply i.succ).comp continuous_subtype_val)

theorem embed_recover (v : S.principal b) : S.embed (S.recover b v) = v.val := Fin.cons_self_tail _

end System
end Equation
end
end ZilberPink.Energy.Characters
