import ZilberPink.BelyiPass
import Mathlib.FieldTheory.IntermediateField.Algebraic

/-!
# Degree bounds under rational polynomials
-/

namespace ZilberPink.Belyi

open Function Set Polynomial
noncomputable section

def bounded (n : ℕ) : Set ℂ := {x | IsIntegral ℚ x ∧ (minpoly ℚ x).natDegree ≤ n}

variable {x : ℂ} {n : ℕ}

theorem bounded_root {p : Poly} (hp : p ≠ 0) (he : value p x = 0) (hn : p.natDegree ≤ n) :
    x ∈ bounded n :=
  ⟨(show IsAlgebraic ℚ x from ⟨p,hp,he⟩).isIntegral,(natDegree_le_of_dvd (minpoly.dvd ℚ x he) hp).trans hn⟩

theorem bounded_zero (hn : 0 < n) : (0:ℂ) ∈ bounded n :=
  bounded_root (p := X) X_ne_zero (by simp [value]) (by simpa using Nat.succ_le_of_lt hn)

theorem bounded_aeval (p : Poly) (hx : x ∈ bounded n) : value p x ∈ bounded n := by
  let K := IntermediateField.adjoin ℚ {x}
  letI : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional hx.1
  have hk : value p x ∈ K := by
    have hu : x ∈ K := IntermediateField.subset_adjoin ℚ _ (mem_singleton _)
    unfold value
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact K.add_mem hp hq
    | monomial k a =>
      rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,aeval_C,aeval_X]
      exact K.mul_mem (K.algebraMap_mem a) (K.pow_mem hu k)
  let u : K := ⟨value p x,hk⟩
  have hi : IsIntegral ℚ (value p x) := (Algebra.IsIntegral.isIntegral (R := ℚ) u).map K.val
  have hl : IntermediateField.adjoin ℚ {value p x} ≤ K := IntermediateField.adjoin_simple_le_iff.mpr hk
  have hd := IntermediateField.finrank_le_of_le_right hl
  rw [IntermediateField.adjoin.finrank hi,show Module.finrank ℚ K = _ from IntermediateField.adjoin.finrank hx.1] at hd
  exact ⟨hi,hd.trans hx.2⟩

theorem bounded_critical {p : Poly} (hp : 0 < p.natDegree) (he : value p.derivative x = 0)
    (hn : p.natDegree ≤ n+1) : value p x ∈ bounded n := by
  apply bounded_aeval p
  refine bounded_root (derivative_ne hp) he ?_
  have := natDegree_derivative_lt hp.ne'
  omega

theorem bounded_one (hx : x ∈ bounded 1) : ∃ q : ℚ, (q:ℂ) = x := by
  have he : (minpoly ℚ x).natDegree = 1 := le_antisymm hx.2 (minpoly.natDegree_pos hx.1)
  exact minpoly.natDegree_eq_one_iff.mp he

end
end ZilberPink.Belyi
