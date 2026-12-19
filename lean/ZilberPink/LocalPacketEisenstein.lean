import ZilberPink.KummerEisenstein
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# Eisenstein congruences over a ring of integers

The cover reduces to a power of the variable at
the chosen prime. Its constant coefficient need
only vanish modulo that prime.
-/

namespace ZilberPink.Precision.LineApprox.LocalPacket

open Polynomial
noncomputable section
open scoped NumberField

variable {E : Type} [Field E]

def Ramified (P : Ideal (𝓞 E)) (p : Polynomial (𝓞 E)) : Prop :=
  p.Monic ∧ 0 < p.natDegree ∧ p.map (Ideal.Quotient.mk P) = X^p.natDegree

theorem ramified_pow (P : Ideal (𝓞 E)) {n : ℕ} (hn : 0 < n) : Ramified P (X^n) := by
  simp [Ramified,monic_X_pow,hn]

def perturb (m : ℕ) (c : 𝓞 E) (k : ℕ) (q : Polynomial (𝓞 E)) :=
  X^m + (C c + C (k:𝓞 E)^2*q)

variable {m k : ℕ} {c : 𝓞 E} {q p : Polynomial (𝓞 E)} (hq : q.natDegree < m)
include hq

private theorem low_degree : (C c + C (k:𝓞 E)^2*q).natDegree < (X^m : Polynomial (𝓞 E)).natDegree := by
  rw [← C_pow,natDegree_X_pow]
  exact (natDegree_add_le _ _).trans_lt (max_lt (by simp; omega) ((natDegree_C_mul_le _ _).trans_lt hq))

theorem perturb_degree : (perturb m c k q).natDegree = m := by
  rw [perturb,natDegree_add_eq_left_of_natDegree_lt (low_degree hq),natDegree_X_pow]

theorem perturb_monic : (perturb m c k q).Monic :=
  (monic_X_pow m).add_of_left (degree_lt_degree (low_degree hq))

theorem perturb_irreducible [NumberField E] {P : Ideal (𝓞 E)} (hP : P.IsPrime) (hm : 2 ≤ m)
    (hc : c ∈ P) (hc' : c ∉ P^2) (hk : (k:𝓞 E) ∈ P) (hp : Ramified P p) :
    Irreducible (((perturb m c k q).comp p).map (algebraMap (𝓞 E) E)) := by
  let f := (perturb m c k q).comp p
  let φ := Ideal.Quotient.mk P
  have hf : f.Monic := (perturb_monic hq).comp hp.1 hp.2.1.ne'
  have hd : f.natDegree = m*p.natDegree := by unfold f; rw [natDegree_comp,perturb_degree hq]
  have he : f.map φ = X^f.natDegree := by
    rw [hd]
    unfold f perturb
    rw [map_comp,hp.2.2]
    simp only [Polynomial.map_add,Polynomial.map_C,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,
      show φ c = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hc,
      show φ (k:𝓞 E) = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hk,
      C_0,zero_pow two_ne_zero,zero_mul,add_zero,pow_comp,X_comp,← pow_mul,mul_comm]
  have hlo (p : Polynomial (𝓞 E)) (h : p.map φ = X^p.natDegree) (n : ℕ) (hn : n < p.natDegree) :
      p.coeff n ∈ P := by
    have h' := congrArg (fun f => Polynomial.coeff f n) h
    simp only [coeff_map,coeff_X_pow,if_neg hn.ne] at h'
    exact Ideal.Quotient.eq_zero_iff_mem.mp h'
  have hie : f.IsEisensteinAt P := by
    constructor
    · rw [hf.leadingCoeff]
      letI := hP
      exact P.one_notMem
    · intro n hn
      exact hlo f he n hn
    · have h₀ : f.coeff 0 = (p.eval 0)^m + (c + (k:𝓞 E)^2*q.eval (p.eval 0)) := by
        rw [coeff_zero_eq_eval_zero]
        simp only [f,eval_comp,perturb,eval_add,eval_pow,eval_X,eval_mul,eval_C]
      have ha : (p.eval 0)^m ∈ P^2 := by
        rw [← coeff_zero_eq_eval_zero]
        exact (Ideal.pow_le_pow_right hm) (Ideal.pow_mem_pow (hlo p hp.2.2 _ hp.2.1) _)
      have hb : (k:𝓞 E)^2*q.eval (p.eval 0) ∈ P^2 :=
        (P^2).mul_mem_right _ (Ideal.pow_mem_pow hk _)
      rw [h₀]
      intro h
      apply hc'
      convert (P^2).sub_mem ((P^2).sub_mem h ha) hb using 1
      abel
  exact hf.irreducible_iff_irreducible_map_fraction_map.mp
    (hie.irreducible hP hf.isPrimitive (hd.symm ▸ Nat.mul_pos (by omega) hp.2.1))

end
end ZilberPink.Precision.LineApprox.LocalPacket
