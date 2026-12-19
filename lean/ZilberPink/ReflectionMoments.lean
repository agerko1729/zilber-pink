import ZilberPink.ReflectionRecursion

/-!
# Recovering every mixed moment from the two power traces
-/

namespace ZilberPink.Reflection

open Scott

variable {K : Type} [Field K] [CharZero K] {r : ℕ} {A R B S : Mat K r}

theorem moments (hr : Contracts R) (hs : Contracts S)
    (ha : ∀ n : ℕ, (A^n).trace = (B^n).trace) (he : R.trace = S.trace)
    (hc : ∀ n : ℕ, ((A*(1+R))^n).trace = ((B*(1+S))^n).trace) :
    ∀ n : ℕ, (A^n * R).trace = (B^n * S).trace := by
  have H (t : ℕ) : ∀ j n, 0 < j → j+n = t → marked A R j n = marked B S j n := by
    induction t using Nat.strong_induction_on with
    | h t ih =>
      intro j n hj hsum
      have ht : 0 < t := by omega
      let D := marked A R t 0 - marked B S t 0
      have hm (l : ℕ) : ∀ i, 0 < i → i+l = t → marked A R i l - marked B S i l = D := by
        induction l with
        | zero =>
          intro i _ hi
          rw [show i = t by omega]
        | succ l hl =>
          intro i hi he'
          rw [marked_succ _ _ _ _ hr,marked_succ _ _ _ _ hs,
            ih i (by omega) i 0 hi (by omega),ih (1+l) (by omega) 1 l (by omega) rfl,
            add_sub_add_right_eq_sub]
          exact hl (i+1) (by omega) (by omega)
      have hu (l : ℕ) : ∀ i, i+l = t → mixed A R i l - mixed B S i l = (l:K)*D := by
        induction l with
        | zero =>
          intro i _
          simp only [mixed,pow_zero,mul_one,ha,sub_self,Nat.cast_zero,zero_mul]
        | succ l hl =>
          intro i hi
          rw [mixed_succ,mixed_succ,add_sub_add_comm,hl (i+1) (by omega),
            hm l (i+1) (by omega) (by omega),Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      have hv := hu t 0 (zero_add _)
      simp only [mixed,pow_zero,one_mul,hc,sub_self] at hv
      have hz : D = 0 := (mul_eq_zero.mp hv.symm).resolve_left (Nat.cast_ne_zero.mpr ht.ne')
      exact sub_eq_zero.mp ((hm n j hj hsum).trans hz)
  intro n
  by_cases hn : n = 0
  · simpa only [hn,pow_zero,one_mul] using he
  simpa only [marked,pow_zero,one_mul] using H n n 0 (Nat.pos_of_ne_zero hn) (Nat.add_zero _)

end ZilberPink.Reflection
