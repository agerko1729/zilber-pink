import ZilberPink.CMPrincipal

/-!
# Subtracting the principal part of an invariant function
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

namespace CM

variable {q f g : ℂ → ℂ} {n m : ℕ} {a b : ℂ}

structure Generator (q : ℂ → ℂ) (s : ℕ) (j : ℂ → ℂ) : Prop where
  pos : 0 < s
  parameter : Tendsto q cusp (𝓝 0)
  nonzero : ∀ z, q z ≠ 0
  modular : Modular j
  leading : Term q s j 1
  orders : ∀ {n f a}, Modular f → Term q n f a → a ≠ 0 → s ∣ n

theorem Modular.subtractPower (h : Modular f) (k : Modular g) (a : ℂ) (n : ℕ) :
    Modular (fun z => f z - a * g z ^ n) :=
  ⟨fun z hz => (h.analytic z hz).sub (analyticAt_const.mul ((k.analytic z hz).pow n)),
    fun z hz => by rw [h.inv z hz,k.inv z hz],fun z hz => by rw [h.shift z hz,k.shift z hz]⟩

namespace Generator

variable {j : ℂ → ℂ} {s : ℕ} (G : Generator q s j)
include G

theorem subtractPower (h : Term q (n+1) f a) (he : n+1 = s*m) :
    Expansion cusp q (cleared q n (fun z => f z - a * j z ^ m)) := by
  have ht : Term q (n+1) (fun z => a * j z ^ m) a := by
    simpa only [he,zero_add,one_pow,mul_one] using (Term.const h.integral).mul (G.leading.pow m)
  have hs := h.sub ht
  rw [sub_self] at hs
  exact hs.lower G.nonzero

open Polynomial

/-- Subtract powers of a normalized generator until the remainder
is holomorphic at the cusp. -/
theorem polynomial (h : Modular f) (he : Expansion cusp q (cleared q n f)) :
    ∃ p : Polynomial O, s * p.natDegree ≤ n ∧ ∀ z : ℂ, 0 < z.im → aeval (j z) p = f z := by
  induction n generalizing f with
  | zero =>
    obtain ⟨c,hc,ht⟩ := he.coeff
    have hh : Tendsto f cusp (𝓝 c) := by
      simpa only [show cleared q 0 f = f from funext fun _ => by simp [cleared]] using ht
    exact ⟨C ⟨c,hc⟩,by simp,fun z hz => by rw [aeval_C,h.constant hh z hz]; rfl⟩
  | succ n ih =>
    obtain ⟨c,hc,ht⟩ := he.coeff
    have hu : Term q (n+1) f c := ⟨he,ht⟩
    by_cases hc' : c = 0
    · subst c
      obtain ⟨p,hp,hh⟩ := ih h (hu.lower G.nonzero)
      exact ⟨p,hp.trans (Nat.le_succ _),hh⟩
    obtain ⟨k,hk⟩ := G.orders h hu hc'
    obtain ⟨p,hp,hh⟩ := ih (h.subtractPower G.modular c k) (G.subtractPower hu hk)
    let a : O := ⟨c,hc⟩
    have hpk : p.natDegree < k := lt_of_mul_lt_mul_left (by omega : s*p.natDegree < s*k) (Nat.zero_le _)
    have hd : (C a * X^k + p).natDegree ≤ k :=
      (natDegree_add_le ..).trans (max_le ((natDegree_C_mul_le ..).trans_eq (natDegree_X_pow k)) hpk.le)
    refine ⟨C a * X^k + p,(Nat.mul_le_mul_left _ hd).trans_eq hk.symm,fun z hz => ?_⟩
    rw [map_add,map_mul,map_pow,aeval_C,aeval_X,hh z hz]
    change c * j z ^ k + (f z - c * j z ^ k) = _
    ring

end Generator

end CM
end
end ZilberPink.Legendre
