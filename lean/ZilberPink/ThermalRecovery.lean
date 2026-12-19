import ZilberPink.ThermalBit

namespace ZilberPink.Thermal

open Set Function Filter
open scoped Topology
noncomputable section

open Matrix
variable {I K : Type*} [Field K] [CharZero K]

def insertBit (A : Bit → Bit → I → K) (a b c : Bit) (i : I) := (phase a b c:K)*A a b i

def undoBit (B : Bit → Bit → Bit → I → K) (a b : Bit) (i : I) :=
  ∑ t, ∑ c, (sign c t:K) * B (a+t) (b+t) c i

/-- The index i stands for every other leg, including any extra legs. -/
theorem recover_bit (A : Bit → Bit → I → K) (a b : Bit) (i : I) :
    undoBit (insertBit A) a b i = A b a i := by
  have ht (t : Bit) : a+t+(b+t) = a+b := by
    fin_cases a <;> fin_cases b <;> fin_cases t <;> decide
  have he (u v t : Bit) : (∑ c, (sign c t:K) * (phase u v c:K)) =
      if t = u+v then 1 else 0 := by
    have hr := congrArg (fun z : ℚ => (z:K)) (recover u v t)
    push_cast at hr
    simpa only [mul_comm,apply_ite,Rat.cast_zero,Rat.cast_one] using hr
  unfold undoBit insertBit
  simp only [← mul_assoc,← Finset.sum_mul,he,ht,ite_mul,one_mul,zero_mul]
  rw [Finset.sum_ite_eq',if_pos (Finset.mem_univ _),(swap_indices a b).1,(swap_indices a b).2]

theorem insertBit_injective : Injective (insertBit (K := K) (I := I)) := by
  intro A B he
  funext a b i
  rw [← recover_bit A b a i,he,recover_bit]

theorem insertBit_norm_sq [Fintype I] (A : Bit → Bit → I → ℂ) :
    (∑ a, ∑ b, ∑ i, ∑ c, ‖insertBit A a b c i‖^2) = (∑ a, ∑ b, ∑ i, ‖A a b i‖^2)/2 := by
  unfold insertBit
  simp_rw [Fin.sum_univ_two (fun c => ‖(phase _ _ c:ℂ) * _‖^2),norm_mul,norm_phase]
  simp only [div_eq_mul_inv,Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ => ?_
  ring

theorem log_norm_insert : Real.log (Real.sqrt (1/2)) = -Real.log 2/2 := by
  rw [Real.log_sqrt (by norm_num),one_div,Real.log_inv]

theorem phase_finite (F : AbsoluteValue K ℝ) (h : F 2 = 1) (a b c : Bit) :
    F (phase a b c:K) = 1 := by
  have he := (abs_eq (show 0 ≤ (1/2:ℚ) by norm_num)).mp (abs_phase a b c)
  rcases he with he | he <;> rw [he] <;> simp [h]

/-- At a finite place each integral operation has operator norm at most one.
Two such operations in reverse recover the original sign matrix. -/
theorem smith_price (P : Matrix Bit Bit ℤ → ℝ)
    (hP : ∀ U T V, U*T*V ≠ 0 → P (U*T*V) ≤ P T) :
    P sign = P !![1,0;0,2] := by
  obtain ⟨U,V,W,Y,_,hV,hW,_,he⟩ := smith
  have hr : V * !![1,0;0,2] * Y = sign := by
    rw [← he,← mul_assoc V,← mul_assoc V,hV,one_mul,mul_assoc,hW,mul_one]
  have hn : sign ≠ 0 := fun hh => by
    have := congrArg (fun T => T 0 0) hh
    norm_num [sign] at this
  have hd : (!![1,0;0,2] : Matrix Bit Bit ℤ) ≠ 0 := fun hh => hn (by rw [← hr,hh,mul_zero,zero_mul])
  exact le_antisymm (hr ▸ hP V _ Y (by rwa [hr])) (he ▸ hP U _ W (by rwa [he]))

end
end ZilberPink.Thermal
