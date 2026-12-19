import ZilberPink.CycloFourier

/-!
# Compressing a bounded set of exponents modulo a prime

Partition the residues of each frequency into
intervals of length n. Two simultaneous
multiples lie in the same box.
-/

namespace ZilberPink.CycloSpecialization

open Polynomial
noncomputable section
open scoped NumberField

private theorem congruent_boxes {p C n : ℕ} (hp : 0 < p) (hn : 0 < n) (h : p ≤ C*n) (S : Finset ℕ) :
    ∃ a b : ℕ, a < b ∧ b ≤ C^S.card ∧ ∀ i ∈ S, (a*i % p)/n = (b*i % p)/n := by
  classical
  let f : Fin (C^S.card+1) → (S → Fin C) := fun a i => ⟨(a.val*i.val%p)/n,
    (Nat.div_lt_iff_lt_mul hn).mpr ((Nat.mod_lt _ hp).trans_le h)⟩
  have hf : ¬ Function.Injective f := by
    intro hh
    have hc := Fintype.card_le_of_injective f hh
    simp at hc
  unfold Function.Injective at hf
  push Not at hf
  obtain ⟨a,b,he,ha⟩ := hf
  wlog hab : a < b generalizing a b
  · exact this b a he.symm ha.symm (lt_of_le_of_ne (le_of_not_gt hab) ha.symm)
  exact ⟨a,b,hab,Nat.le_of_lt_succ b.isLt,fun i hi => congrArg Fin.val (congrFun he ⟨i,hi⟩)⟩

private theorem nearby {x y n : ℕ} (hn : 0 < n) (h : x/n = y/n) : x ≤ y+n := by
  have he := Nat.mod_add_div x n
  have hv := Nat.mod_add_div y n
  have ht := Nat.mod_lt x hn
  rw [h] at he
  omega

theorem inverse_generator {p k : ℕ} {ζ : ℂ} (hp : Nat.Prime p) (hζ : IsPrimitiveRoot ζ p)
    (hk : 0 < k) (hk' : k < p) : ∃ ξ : ℂ, IsPrimitiveRoot ξ p ∧ ξ^k = ζ := by
  letI : NeZero p := ⟨hp.ne_zero⟩
  have hc (j : ℕ) (hj : 0 < j) (hj' : j < p) : j.Coprime p :=
    (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hj hj')).symm
  obtain ⟨i,hi,he⟩ := (hζ.pow_of_coprime k (hc k hk hk')).eq_pow_of_pow_eq_one hζ.pow_eq_one
  have hi' : 0 < i := by
    apply Nat.pos_of_ne_zero
    rintro rfl
    exact hζ.ne_one hp.one_lt he.symm
  exact ⟨ζ^i,hζ.pow_of_coprime i (hc i hi' hi),by rw [pow_right_comm,he]⟩

theorem compress {p C n : ℕ} {ζ : ℂ} (hp : Nat.Prime p) (hζ : IsPrimitiveRoot ζ p)
    (hn : 0 < n) (h : p ≤ C*n) (S : Finset ℕ) (hS : C^S.card < p) :
    ∃ (k : ℕ) (ξ : ℂ), 0 < k ∧ k ≤ C^S.card ∧ IsPrimitiveRoot ξ p ∧ ξ^k = ζ ∧
      ∀ i ∈ S, ∃ j ≤ 2*n, ξ^n*ζ^i = ξ^j := by
  obtain ⟨a,b,hab,hb,he⟩ := congruent_boxes hp.pos hn h S
  let k := b-a
  have hk : 0 < k := Nat.sub_pos_of_lt hab
  have hk' : k ≤ C^S.card := (Nat.sub_le _ _).trans hb
  obtain ⟨ξ,hξ,hg⟩ := inverse_generator hp hζ hk (hk'.trans_lt hS)
  refine ⟨k,ξ,hk,hk',hξ,hg,fun i hi => ?_⟩
  have hx := nearby hn (he i hi)
  have hy := nearby hn (he i hi).symm
  let j := n+b*i%p - a*i%p
  refine ⟨j,by omega,?_⟩
  apply mul_right_cancel₀ (pow_ne_zero (a*i) (hξ.ne_zero hp.ne_zero))
  calc
    _ = ξ^n * ξ^(b*i) := by
      rw [← hg,← pow_mul,mul_assoc,← pow_add,← add_mul,show k+a=b by omega]
    _ = ξ^(n+b*i%p) := by rw [pow_eq_pow_mod (b*i) hξ.pow_eq_one,pow_add]
    _ = _ := by rw [pow_eq_pow_mod (a*i) hξ.pow_eq_one,← pow_add,show j+a*i%p=n+b*i%p by omega]

end
end ZilberPink.CycloSpecialization
