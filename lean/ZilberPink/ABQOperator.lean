import ZilberPink.ABQPower
import ZilberPink.ABQAdjoin
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic

/-!
# Clearing powers by Cayley–Hamilton

If a positive power of an operator congruent to one
modulo four is in a subalgebra, multiplying the operator
by a controlled power of two puts it in that subalgebra.
-/

namespace ZilberPink.DyadicOrbit

open Module
noncomputable section

local notation "R" => ℤ_[2]

variable {E : Type} [AddCommGroup E] [Module R E] [Module.Free R E] [Module.Finite R E]
    (A : Subalgebra R (Module.End R E))

private theorem clear_algebra {T : Module.End R E} {c : R} (h : c • T ∈ A) {U : Module.End R E}
    (hU : U ∈ Algebra.adjoin R {T}) : c^(finrank R E) • U ∈ A := by
  obtain ⟨p,hp⟩ := Algebra.adjoin_mem_exists_aeval R T hU
  let q := p %ₘ T.charpoly
  have hq : q.natDegree ≤ finrank R E :=
    (Polynomial.natDegree_modByMonic_le _ T.charpoly_monic).trans_eq T.charpoly_natDegree
  have he : U = Polynomial.aeval T q := hp.symm.trans (T.aeval_eq_aeval_mod_charpoly p)
  rw [he,Polynomial.aeval_eq_sum_range,Finset.smul_sum]
  refine A.sum_mem fun i hi => ?_
  have hi' : i ≤ finrank R E := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans hq
  rw [smul_comm,← Nat.sub_add_cancel hi',pow_add,mul_smul,← smul_pow]
  exact A.smul_mem (A.smul_mem (A.pow_mem h i) _) _

theorem clear_operator {B T : Module.End R E} (he : B = 1 + (4:R) • T)
    {m N : ℕ} (hm : 0 < m) (hN : m ≤ N) (hB : B^m ∈ A) :
    (2:R)^((Nat.log 2 N + 2)*finrank R E) • B ∈ A := by
  obtain ⟨s,p,hs,hp⟩ := power_expansion T hm
  let U := T+(2:R) • Polynomial.aeval T p
  have heq : Algebra.adjoin R {U} = Algebra.adjoin R {T} := adjoin_perturbation T (LinearMap.isIntegral T).fg_adjoin_singleton p
  have hb : B ∈ Algebra.adjoin R {U} := by
    rw [heq,he]
    let J := Algebra.adjoin R {T}
    have hT : T ∈ J := Algebra.subset_adjoin rfl
    exact J.add_mem J.one_mem (J.smul_mem hT 4)
  have hu : (2:R)^(s+2) • U ∈ A := by
    rw [he,hp] at hB
    exact (A.toSubmodule.add_mem_iff_right A.one_mem).mp hB
  have hle : s+2 ≤ Nat.log 2 N + 2 := Nat.add_le_add_right (Nat.le_log_of_pow_le (by decide) (hs.trans hN)) _
  have ha : (2:R)^(Nat.log 2 N + 2) • U ∈ A := by
    rw [← Nat.sub_add_cancel hle,pow_add,mul_smul]
    exact A.smul_mem hu _
  rw [pow_mul]
  exact clear_algebra A ha hb

end
end ZilberPink.DyadicOrbit
