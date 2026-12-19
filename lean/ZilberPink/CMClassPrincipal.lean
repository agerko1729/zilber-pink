import ZilberPink.CMClassCRT
import ZilberPink.CMClassFinite

/-!
# Reaching the principal point by large prime steps

Start with a primitive equation. Change basis to avoid all
small prime divisors of the leading coefficient. Multiplying
the argument by each remaining prime factor preserves the
discriminant. Intermediate equations may be imprimitive.
-/

namespace ZilberPink.Legendre.CM

open UpperHalfPlane MatrixGroups
noncomputable section
variable {z : ℂ} {m : ℕ} {a b c : ℤ}

private theorem same_parity (hd : 4*a*c - b^2 = m) : ∃ k : ℤ, 2*k = b + (m%2 : ℕ) := by
  have hb : (b^2) % 2 = b % 2 := by
    rw [pow_two,Int.mul_emod]
    rcases show b % 2 = 0 ∨ b % 2 = 1 by omega with h | h <;> simp [h]
  have he : 4*(a*c) - b^2 = m := by rwa [← mul_assoc]
  exact ⟨(b+↑(m%2))/2,by omega⟩

theorem Equation.exists_principal_shift (h : Equation m z 1 b c) :
    ∃ k : ℤ, z+(k:ℂ) = principal m := by
  obtain ⟨k,hk⟩ := same_parity h.discr
  have hi : 2*(k:ℂ) = (b:ℂ) + ↑(m%2) := by
    simpa only [Int.cast_mul,Int.cast_ofNat,Int.cast_add,Int.cast_natCast] using congrArg (fun n : ℤ => (n : ℂ)) hk
  refine ⟨k,?_⟩
  rw [h.eq_root,formRoot,principal,Int.cast_one,mul_one]
  linear_combination hi/2

variable {P : ℂ → Prop} (B : ℕ)
    (hSL : ∀ (g : SL(2,ℤ)) (v : ℂ), v ∈ Points m → P v → P (frac g v))
    (hstep : ∀ p : ℕ, p.Prime → B < p → ∀ v ∈ Points m, (p:ℂ)*v ∈ Points m → P v → P ((p:ℂ)*v))

include hSL hstep in
private theorem transfer_of_leading {z : ℂ} {a b c : ℤ}
    (h : Equation m z a b c) (hlarge : ∀ p : ℕ, p.Prime → (p:ℤ) ∣ a → B < p)
    (hz : P z) : principal m ∈ primitivePoints m ∧ P (principal m) := by
  by_cases he : a = 1
  · subst a
    obtain ⟨k,hk⟩ := h.exists_principal_shift
    have hP := hSL (trans k) z h.mem hz
    rw [frac_trans,hk] at hP
    have hs := h.shift k
    rw [hk] at hs
    refine ⟨⟨_,_,_,hs,fun p hp h => ?_⟩,hP⟩
    have hd : p ∣ 1 := by exact_mod_cast h.1
    exact hp.ne_one (Nat.dvd_one.mp hd)
  have ha := h.pos
  obtain ⟨p,hp,hpa⟩ := Nat.exists_prime_and_dvd (show a.toNat ≠ 1 by omega)
  have hd : (p:ℤ) ∣ a := by
    rw [← Int.toNat_of_nonneg ha.le]
    exact_mod_cast hpa
  have hb := hlarge p hp hd
  obtain ⟨d,hd⟩ := hd
  have h' := h.dilate hp.pos hd
  have hd' : d ∣ a := ⟨p,hd.trans (mul_comm _ _)⟩
  have hh := h'.pos
  have hlt : d < a := by
    have hu : 1 < (p:ℤ) := by exact_mod_cast hp.one_lt
    rw [hd]
    simpa using mul_lt_mul_of_pos_right hu hh
  exact transfer_of_leading h' (fun q hq he => hlarge q hq (he.trans hd')) (hstep p hp hb z h.mem h'.mem hz)
termination_by a.toNat
decreasing_by omega

theorem principal_of_prime_steps (hz : z ∈ primitivePoints m) (B : ℕ)
    (hSL : ∀ (g : SL(2,ℤ)) (v : ℂ), v ∈ Points m → P v → P (frac g v))
    (hstep : ∀ p : ℕ, p.Prime → B < p → ∀ v ∈ Points m, (p:ℂ)*v ∈ Points m → P v → P ((p:ℂ)*v))
    (hP : P z) : P (principal m) := by
  obtain ⟨a,b,c,h,hp⟩ := hz
  obtain ⟨g,hg⟩ := hp.exists_large_leading B
  exact (transfer_of_leading B hSL hstep (h.act g) hg (hSL g z h.mem hP)).2

theorem principal_mem_primitivePoints (hz : z ∈ Points m) : principal m ∈ primitivePoints m := by
  obtain ⟨a,b,c,h⟩ := hz
  exact (transfer_of_leading (P := fun _ => True) 0 (fun _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ _ => trivial) h (fun _ hp _ => hp.pos) trivial).1

end
end ZilberPink.Legendre.CM
