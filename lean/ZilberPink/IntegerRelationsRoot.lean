import ZilberPink.CoefficientMotionTangent
import Mathlib.Algebra.MvPolynomial.Equiv

/-!
# Simple integral polynomial relations in the independent coordinates of a tuple
-/

namespace ZilberPink.ArithmeticDerivation

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates

namespace IntegerRelations
open Specialization
variable {n k : ℕ} {x : Vec n} {a : Vec k} {u : ℂ}

abbrev Ring (k : ℕ) := MvPolynomial (Fin k) ℤ

def value (x : Vec n) : Ring n →+* ℂ := (MvPolynomial.aeval x).toRingHom

theorem jet_cons (p : Ring (k+1)) (a : Vec k) (u : ℂ) :
    value (Fin.cons u a) p = (MvPolynomial.finSuccEquiv ℤ k p).eval₂ (value a) u := by
  open MvPolynomial in
  induction p using MvPolynomial.induction_on with
  | C c =>
    have he : finSuccEquiv ℤ k (C c) = Polynomial.C (C c) := (finSuccEquiv ℤ k).commutes c
    rw [he,Polynomial.eval₂_C]
    simp [value]
  | add p q hp hq => rw [map_add,map_add,Polynomial.eval₂_add,hp,hq]
  | mul_X p i hp =>
    rw [map_mul,map_mul,Polynomial.eval₂_mul,hp]
    cases i using Fin.cases <;> simp [value,finSuccEquiv_X_zero,finSuccEquiv_X_succ]

theorem dependent_cons (C : Chart x k) (i : Fin n) : ¬ AlgebraicIndependent ℚ (Fin.cons (x i) (x ∘ C.idx)) := by
  intro h
  obtain ⟨δ,he⟩ := independent_partial h 0
  have hp : evaluate x δ = 0 := by
    apply project_injective C (lies_in_tangent x δ) (relationTangent x).zero_mem
    funext j
    change δ (x (C.idx j)) = 0
    simpa using he j.succ
  have hn : δ (x i) = 1 := by simpa using he 0
  exact one_ne_zero (hn.symm.trans (congrFun hp i))

theorem simple_root (hi : AlgebraicIndependent ℚ a) (hd : ¬ AlgebraicIndependent ℚ (Fin.cons u a)) :
    ∃ f : Polynomial (Ring k), f.eval₂ (value a) u = 0 ∧ f.derivative.eval₂ (value a) u ≠ 0 := by
  haveI : Algebra.IsAlgebraic ℤ ℚ := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
  have hc : Injective (value a) := algebraicIndependent_iff_injective_aeval.mp
    ((Algebra.IsAlgebraic.algebraicIndependent_iff ℤ ℚ).mpr hi)
  have hn : ¬ Injective (value (Fin.cons u a)) := fun h =>
    hd ((Algebra.IsAlgebraic.algebraicIndependent_iff ℤ ℚ).mp (algebraicIndependent_iff_injective_aeval.mpr h))
  let H := fun d : ℕ => ∃ p : Polynomial (Ring k), p.natDegree = d ∧ p ≠ 0 ∧ p.eval₂ (value a) u = 0
  have hex : ∃ d, H d := by
    unfold Injective at hn
    push Not at hn
    obtain ⟨p,q,he,hne⟩ := hn
    let f := MvPolynomial.finSuccEquiv ℤ k (p-q)
    refine ⟨_,f,rfl,?_ ,?_⟩
    · exact (map_ne_zero_iff _ (MvPolynomial.finSuccEquiv ℤ k).injective).mpr (sub_ne_zero.mpr hne)
    rw [show f = _ from rfl,←jet_cons,map_sub,he,sub_self]
  obtain ⟨d,⟨f,hf,h₀,he⟩,hm⟩ := exists_minimal_of_wellFoundedLT H hex
  have hp := Polynomial.natDegree_pos_of_eval₂_root h₀ (value a) he (fun z hz => hc (hz.trans (map_zero _).symm))
  have hder : f.derivative ≠ 0 := fun h => hp.ne' (Polynomial.natDegree_eq_zero_of_derivative_eq_zero h)
  have hlt := (Polynomial.natDegree_derivative_lt hp.ne').trans_eq hf
  exact ⟨f,he,fun hz => hlt.not_ge (hm ⟨_,rfl,hder,hz⟩ hlt.le)⟩
end IntegerRelations
end
end ZilberPink.ArithmeticDerivation
