import ZilberPink.RatioLogPigeon
import ZilberPink.RatioLogSize

/-!
# A uniform auxiliary vector over fields of bounded degree

The unknowns are rational integers. Only the degree of the field
and the sizes of the conjugates enter the estimate.
-/

namespace ZilberPink.RatioLog

open NumberField
open scoped NumberField
noncomputable section

variable {K : Type} [Field K] [NumberField K] {I J : Type} [Fintype I] [Fintype J]

theorem exists_small_kernel {m : ℕ} (a : I → J → K) (ha : ∀ i j, Sized (a i j) m)
    (hj : Fintype.card J ≤ 2^m) (hr : 6*Module.finrank ℚ K * Fintype.card I < Fintype.card J) :
    ∃ c : J → ℤ, c ≠ 0 ∧ (∀ j, |c j| ≤ 2^(m+3)) ∧ ∀ i, ∑ j, (c j:K)*a i j = 0 := by
  classical
  let U := J → Fin (2^(m+3))
  let f := fun (v : U) (i : I) => ∑ j, ((v j).val:K)*a i j
  have h (v : U) (i : I) : Sized (f v i) (3*m+3) := by
    rw [show 3*m+3 = m+(m+3+m) by omega]
    exact Sized.sum (fun j => (Sized.nat (v j).isLt.le).mul (ha i j)) hj
  have hb : 4*2^(3*m+3)+1 ≤ 2^(3*(m+3)) := by
    rw [show 3*(m+3) = 3*m+3+6 by omega,pow_add 2 (3*m+3)]
    have hp : 0 < 2^(3*m+3) := by positivity
    omega
  have hc : (4*2^(3*m+3)+1)^(2*Module.finrank ℚ K * Fintype.card I) < Fintype.card U := by
    unfold U
    rw [Fintype.card_fun,Fintype.card_fin]
    refine (Nat.pow_le_pow_left hb _).trans_lt ?_
    rw [← pow_mul,← pow_mul,show 3*(m+3)*(2*Module.finrank ℚ K*Fintype.card I) =
      (m+3)*(6*Module.finrank ℚ K*Fintype.card I) by ring]
    exact Nat.pow_lt_pow_right (by decide) (Nat.mul_lt_mul_of_pos_left hr (by omega))
  obtain ⟨x,y,hne,he⟩ := pigeon f (2^(3*m+3)) (fun v i => (h v i).integral)
    (fun v i σ => by simpa using (h v i).bound σ) hc
  refine ⟨fun j => (x j).val-(y j).val,?_,?_,?_⟩
  · intro hz
    apply hne
    funext j
    exact Fin.ext (Int.natCast_inj.mp (sub_eq_zero.mp (congrFun hz j)))
  · intro j
    have hx : ((x j).val:ℤ) ≤ 2^(m+3) := by exact_mod_cast (x j).isLt.le
    have hy : ((y j).val:ℤ) ≤ 2^(m+3) := by exact_mod_cast (y j).isLt.le
    change |((x j).val:ℤ)-(y j).val| ≤ 2^(m+3)
    exact abs_le.mpr ⟨by omega,by omega⟩
  intro i
  simp only [Int.cast_sub,Int.cast_natCast,sub_mul,Finset.sum_sub_distrib,sub_eq_zero]
  exact congrFun he i

end
end ZilberPink.RatioLog
