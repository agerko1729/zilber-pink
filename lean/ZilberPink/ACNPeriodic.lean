import ZilberPink.ACNPrime
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Periodic vectors at principal level are fixed

This applies in characteristic zero even if the integral
matrix itself has infinite order.
-/

namespace ZilberPink.PrincipalLevel

noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable {K : Type} [Field K] [CharZero K] {m p n : ℕ} {A : Matrix ι ι ℤ} {v : ι → K}

theorem fixed_of_geom (h : (geom A n).det ≠ 0) (hv : (cast K (A^n)).mulVec v = v) :
    (cast K A).mulVec v = v := by
  have hu : IsUnit (cast K (geom A n)).det := by
    rw [cast,← RingHom.map_det,isUnit_iff_ne_zero]
    exact Int.cast_ne_zero.mpr h
  have he : (cast K (A-1)).mulVec v = 0 := by
    have ht : geom A n * (A-1) = A^n-1 := geom_sum_mul A n
    apply Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr hu)
    rw [Matrix.mulVec_mulVec,← map_mul,ht,map_sub,map_one,Matrix.sub_mulVec,Matrix.one_mulVec,hv,
      sub_self,Matrix.mulVec_zero]
  rwa [map_sub,map_one,Matrix.sub_mulVec,Matrix.one_mulVec,sub_eq_zero] at he

theorem AtLevel.fixed_of_prime [Fact p.Prime] (h : AtLevel m A) (hd : p ∣ m)
    (hp : ∀ B : Matrix ι ι ℤ, AtLevel m B → (geom B p).det ≠ 0)
    (hn : 0 < n) (hv : (cast K (A^n)).mulVec v = v) : (cast K A).mulVec v = v := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hpn : p ∣ n
    · have hq : 1 < p := (Fact.out : Nat.Prime p).one_lt
      refine ih (n/p) (Nat.div_lt_self hn hq) (Nat.div_pos (Nat.le_of_dvd hn hpn) (by omega)) ?_
      apply fixed_of_geom (hp _ (h.pow (n/p)))
      rwa [← pow_mul,Nat.div_mul_cancel hpn]
    · exact fixed_of_geom ((h.of_dvd hd).geom_ne hpn) hv

theorem AtLevel.fixed (h : AtLevel m A) (hl : m = 3 ∨ m = 4)
    (hn : 0 < n) (hv : (cast K (A^n)).mulVec v = v) : (cast K A).mulVec v = v := by
  rcases hl with rfl | rfl
  · exact h.fixed_of_prime (p := 3) (dvd_refl _) (fun _ => geom_three_ne) hn hv
  · exact h.fixed_of_prime (p := 2) (by decide) (fun _ => geom_two_ne) hn hv

end

end ZilberPink.PrincipalLevel
