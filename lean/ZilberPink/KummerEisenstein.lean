import ZilberPink.LineApproxSize
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.RingTheory.Ideal.Int

/-!
# Simultaneous irreducibility on polynomial covers

Reduction of the monic cover modulo two is a
power of the variable, and zero lies above zero.
This includes every positive power map.
-/

namespace ZilberPink.Precision.LineApprox

open Polynomial
noncomputable section

def ramified (p : Polynomial ℤ) : Prop :=
  p.Monic ∧ 0 < p.natDegree ∧ p.eval 0 = 0 ∧ p.map (Int.castRingHom (ZMod 2)) = X^p.natDegree

theorem ramified_pow {n : ℕ} (hn : 0 < n) : ramified (X^n) := by
  simp [ramified,monic_X_pow,hn,hn.ne']

def perturbed (m : ℕ) (q : Polynomial ℤ) : Polynomial ℤ := X^m + (C 2 + C 4*q)

variable {m : ℕ} {q p : Polynomial ℤ} (hq : q.natDegree < m)
include hq

private theorem perturbation_degree : (C 2 + C 4*q).natDegree < (X^m : Polynomial ℤ).natDegree := by
  rw [natDegree_X_pow]
  exact (natDegree_add_le _ _).trans_lt (max_lt (by simp; omega) ((natDegree_C_mul_le _ _).trans_lt hq))

theorem perturbed_degree : (perturbed m q).natDegree = m := by
  rw [perturbed,natDegree_add_eq_left_of_natDegree_lt (perturbation_degree hq),natDegree_X_pow]

theorem perturbed_monic : (perturbed m q).Monic :=
  (monic_X_pow m).add_of_left (degree_lt_degree (perturbation_degree hq))

theorem perturbed_irreducible (hp : ramified p) : Irreducible ((perturbed m q).comp p) := by
  let f := (perturbed m q).comp p
  have hf : f.Monic := (perturbed_monic hq).comp hp.1 hp.2.1.ne'
  have hd : f.natDegree = m*p.natDegree := by unfold f; rw [natDegree_comp,perturbed_degree hq]
  have hm : 0 < m := by omega
  have he : f.map (Int.castRingHom (ZMod 2)) = X^f.natDegree := by
    rw [hd]
    unfold f perturbed
    rw [map_comp,hp.2.2.2]
    simp only [Polynomial.map_add,Polynomial.map_C,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,
      show Int.castRingHom (ZMod 2) 2 = 0 by decide,show Int.castRingHom (ZMod 2) 4 = 0 by decide,
      C_0,zero_mul,add_zero,pow_comp,X_comp,← pow_mul,mul_comm]
  let I := Ideal.span ({2} : Set ℤ)
  have hie : f.IsEisensteinAt I := by
    constructor
    · rw [hf.leadingCoeff]
      norm_num [I,Ideal.mem_span_singleton]
    · intro n hn
      have h' := congrArg (fun f => Polynomial.coeff f n) he
      simp only [coeff_map,coeff_X_pow,if_neg hn.ne] at h'
      exact Ideal.mem_span_singleton.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h')
    · have h₀ : f.coeff 0 = 2 + 4*q.eval 0 := by
        rw [coeff_zero_eq_eval_zero]
        simp only [f,eval_comp,hp.2.2.1,perturbed,eval_add,eval_pow,eval_X,zero_pow hm.ne',
          zero_add,eval_mul,eval_C]
      rw [h₀,show I^2 = Ideal.span ({4} : Set ℤ) by norm_num [I,Ideal.span_singleton_pow],Ideal.mem_span_singleton]
      omega
  exact hie.irreducible (by change (Ideal.span ({((2:ℕ):ℤ)} : Set ℤ)).IsPrime; infer_instance)
    hf.isPrimitive (hd.symm ▸ Nat.mul_pos hm hp.2.1)

theorem irreducible_perturbed : Irreducible (perturbed m q) := by
  simpa using perturbed_irreducible hq (ramified_pow (n:=1) zero_lt_one)

end
end ZilberPink.Precision.LineApprox
