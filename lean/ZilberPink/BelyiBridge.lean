import ZilberPink.BelyiPass

/-!
# A polynomial merging two of three rational values
-/

namespace ZilberPink.Belyi

open Function Set Polynomial
noncomputable section

private theorem weights {a b c : ℚ} (ha : a < c) (hb : c < b) :
    ∃ m n : ℕ, ((m:ℚ)+1)*(c-b)+((n:ℚ)+1)*(c-a) = 0 := by
  let r := (c-a)/(b-c)
  have hr : 0 < r := div_pos (sub_pos.mpr ha) (sub_pos.mpr hb)
  have hn : 0 < r.num := Rat.num_pos.mpr hr
  have he : r * (r.den:ℚ) = r.num := (eq_div_iff (Nat.cast_ne_zero.mpr r.pos.ne')).mp (Rat.num_div_den r).symm
  have hh : r * (b-c) = c-a := div_mul_cancel₀ _ (sub_ne_zero.mpr hb.ne')
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (show r.num.toNat ≠ 0 by omega)
  obtain ⟨n,hk⟩ := Nat.exists_eq_succ_of_ne_zero r.pos.ne'
  have hi : (r.num:ℚ) = (m:ℚ)+1 := by exact_mod_cast (show r.num = (m:ℤ)+1 by omega)
  rw [hk,Nat.cast_succ,hi] at he
  refine ⟨m,n,?_⟩
  linear_combination (b-c)*he - ((n:ℚ)+1)*hh

def bridge (a b c : ℚ) (m n : ℕ) : Poly :=
  C (((c-a)^(m+1) * (c-b)^(n+1))⁻¹) * (X-C a)^(m+1) * (X-C b)^(n+1)

theorem derivative_bridge (a b c : ℚ) (m n : ℕ) :
    (bridge a b c m n).derivative =
    C (((c-a)^(m+1) * (c-b)^(n+1))⁻¹) * (X-C a)^m * (X-C b)^n *
      (C ((m:ℚ)+1)*(X-C b) + C ((n:ℚ)+1)*(X-C a)) := by
  simp only [bridge,derivative_mul,derivative_pow,derivative_sub,derivative_X,derivative_C,
    zero_mul,zero_add,sub_zero,mul_one,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
  rw [pow_succ (X-C a),pow_succ (X-C b)]
  ring

theorem value_cast (p : Poly) (x : ℚ) : value p (x:ℂ) = (p.eval x:ℚ) :=
  eval₂_at_apply (algebraMap ℚ ℂ) x

theorem exists_bridge {a b c : ℚ} (ha : a < c) (hb : c < b) :
    ∃ p : Poly, 0 < p.natDegree ∧ p.eval a = 0 ∧ p.eval b = 0 ∧ p.eval c = 1 ∧
      ∀ z : ℂ, value p.derivative z = 0 → z = a ∨ z = b ∨ z = c := by
  obtain ⟨m,n,he⟩ := weights ha hb
  let p := bridge a b c m n
  have ht : (c-a)^(m+1)*(c-b)^(n+1) ≠ 0 := mul_ne_zero
    (pow_ne_zero _ (sub_ne_zero.mpr ha.ne')) (pow_ne_zero _ (sub_ne_zero.mpr hb.ne))
  have h₀ : p.eval a = 0 := by simp [p,bridge]
  have h₁ : p.eval b = 0 := by simp [p,bridge]
  have hc : p.eval c = 1 := by
    simp only [p,bridge,eval_mul,eval_C,eval_pow,eval_sub,eval_X,mul_assoc,inv_mul_cancel₀ ht]
  have hp : 0 < p.natDegree := by
    by_contra hn
    have hu := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_not_pos hn)
    rw [hu,eval_C] at h₀ hc
    exact zero_ne_one (h₀.symm.trans hc)
  refine ⟨p,hp,h₀,h₁,hc,?_⟩
  intro z hz
  by_cases hza : z = a
  · exact .inl hza
  by_cases hzb : z = b
  · exact .inr (.inl hzb)
  right; right
  have hu : (algebraMap ℚ ℂ) (((c-a)^(m+1)*(c-b)^(n+1))⁻¹) ≠ 0 :=
    (_root_.map_ne_zero _).mpr (inv_ne_zero ht)
  simp only [value,p,derivative_bridge,map_mul,map_pow,map_sub,map_add,aeval_C,aeval_X] at hz
  have hg := (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (mul_ne_zero hu
    (pow_ne_zero m (sub_ne_zero.mpr hza))) (pow_ne_zero n (sub_ne_zero.mpr hzb)))
  have hw : ((m:ℂ)+1)*((c:ℂ)-b)+((n:ℂ)+1)*((c:ℂ)-a) = 0 := by exact_mod_cast he
  have hk : ((m:ℂ)+1)*(z-b)+((n:ℂ)+1)*(z-a) = 0 := by simpa using hg
  have hn : (m:ℂ)+n+2 ≠ 0 := by exact_mod_cast (show m+n+2 ≠ 0 by omega)
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show ((m:ℂ)+n+2)*(z-c) = 0 by linear_combination hk-hw)).resolve_left hn

end
end ZilberPink.Belyi
