import ZilberPink.CMHeightSlots
import ZilberPink.ComparisonPullbackCost

/-!
# Adjoining a large dyadic dilation at polynomial arithmetic cost
-/

namespace ZilberPink.Precision.Locus.ArithmeticCost

open Coordinates
noncomputable section
variable {n d h : ℕ} {x : Vec n}

theorem norm_dyadic (hx : ArithmeticCost x d h) : ‖x‖ ≤ (2:ℝ)^(h*d) := by
  obtain ⟨J,hJ,_,hm,hd,hh⟩ := hx
  letI := hJ
  let v := fun i => (⟨x i,hm i⟩ : J)
  rw [pow_mul]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  exact norm_le_of_logHeight (algebraMap J ℂ) hd (hh J le_rfl v rfl i)

theorem cons_dyadic (hx : ArithmeticCost x d h) (k : ℕ) :
    ArithmeticCost (Fin.cons ((2:ℂ)^k) x) d (h+k*2) := by
  obtain ⟨J,hJ,hg,hm,hd,hh⟩ := hx
  have hq : (2:ℂ)^k ∈ J := J.pow_mem (by exact J.natCast_mem 2) k
  refine ⟨J,hJ,hg,Fin.forall_fin_succ.mpr ⟨hq,hm⟩,hd,?_⟩
  intro E hE he v hv i
  letI := hE
  cases i using Fin.cases
  · have h₀ : v 0 = (2:E)^k := by
      apply (algebraMap E ℂ).injective
      rw [map_pow,map_ofNat]
      exact congrFun hv 0
    rw [h₀]
    exact ((HeightLE.natCast (K:=E) 2).pow k).mono (Nat.le_add_left ..)
  exact (hh E he (Fin.tail v) (funext fun i => congrFun hv i.succ) _).mono (Nat.le_add_right ..)

theorem exists_large_dilation (hx : ArithmeticCost x d h) (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ ‖x‖ ≤ n ∧ ArithmeticCost (Fin.cons (n:ℂ) x) d (h+(N+h*d)*2) := by
  let k := N+h*d
  refine ⟨2^k,(Nat.le_add_right N _).trans Nat.lt_two_pow_self.le,?_,?_⟩
  · rw [Nat.cast_pow,Nat.cast_ofNat]
    exact hx.norm_dyadic.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_add_left ..))
  rw [Nat.cast_pow,Nat.cast_ofNat]
  exact hx.cons_dyadic _

end
end ZilberPink.Precision.Locus.ArithmeticCost
