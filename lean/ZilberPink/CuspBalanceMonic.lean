import ZilberPink.CuspBalanceLeading

/-!
# Equating monic functions of the two j-values
-/

namespace ZilberPink.Legendre.CuspBalance

open Filter CM Delta Set
open scoped Topology
noncomputable section

open AtInfinity Polynomial

def difference (P Q : Polynomial ℂ) : Bivar := P.map C - C Q

theorem value_difference (P Q : Polynomial ℂ) (x y : ℂ) :
    value (difference P Q) x y = P.eval x - Q.eval y := by
  have he : (evalRingHom y).comp C = RingHom.id ℂ := RingHom.ext fun _ => eval_C
  rw [value,difference,eval₂_sub,eval₂_map,he,eval₂_C]
  rfl

private theorem below {P : Polynomial ℂ} (hP : P.Monic) {i : ℕ} (hi : (X^P.natDegree-P).coeff i ≠ 0) :
    i < P.natDegree := by
  by_contra! h
  apply hi
  rcases h.eq_or_lt with rfl | h
  · rw [coeff_sub,coeff_X_pow_self,hP.coeff_natDegree,sub_self]
  rw [coeff_sub,coeff_X_pow,if_neg h.ne',coeff_eq_zero_of_natDegree_lt h,sub_self]

theorem stableBalance_difference {P Q : Polynomial ℂ} (hP : P.Monic) (hQ : Q.Monic)
    (hd : 0 < P.natDegree) (he : 0 < Q.natDegree) :
    StableBalance P.natDegree Q.natDegree (Equation (difference P Q)) := by
  let d := P.natDegree
  let e := Q.natDegree
  let R := difference (X^d-P) (X^e-Q)
  have hr : LowerWeight d e R := by
    intro i j h
    change (((X^d-P).map C - C (X^e-Q)).coeff i).coeff j ≠ 0 at h
    rw [coeff_sub,coeff_map,coeff_sub] at h
    by_cases h₁ : (C ((X^d-P).coeff i)).coeff j = 0
    · have h₂ : ((C (X^e-Q)).coeff i).coeff j ≠ 0 := fun h₂ => h (by rw [h₁,h₂,sub_self])
      have hi : i = 0 := by
        by_contra hn
        exact h₂ (by rw [coeff_C,if_neg hn,coeff_zero])
      subst i
      rw [coeff_C_zero] at h₂
      rw [mul_zero,zero_add]
      exact Nat.mul_lt_mul_of_pos_left (below hQ h₂) hd
    have hj : j = 0 := by
      by_contra hn
      exact h₁ (by rw [coeff_C,if_neg hn])
    subst j
    rw [coeff_C_zero] at h₁
    rw [mul_zero,add_zero,Nat.mul_comm d e]
    exact Nat.mul_lt_mul_of_pos_left (below hP h₁) he
  have heq : difference P Q = binomial d e 1 R := by
    simp only [R,difference,binomial,Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_X,map_sub,map_one,one_mul]
    ring
  rw [heq]
  exact hr.stableBalance (u:=1) (by simp)

end
end ZilberPink.Legendre.CuspBalance
