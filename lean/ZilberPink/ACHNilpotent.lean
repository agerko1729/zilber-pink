import ZilberPink.ACAFrame
import Mathlib.RingTheory.Nilpotent.Basic

/-!
# A logarithm of a unipotent matrix

Multiplying by the exponential of the negative linear term
leaves an error divisible by its square. Repeat at lower
nilpotence order. Every step respects all field symmetries
of the original matrix.
-/

namespace ZilberPink.Coordinates.HodgeMinors

open NormedSpace
open scoped Matrix.Norms.Frobenius

variable {r : ℕ} {X : Mat r}

private theorem finite_exp {n : ℕ} (hn : X^n = 0) :
    exp X = ∑ i ∈ Finset.range n, (i.factorial:ℂ)⁻¹ • X^i := by
  rw [exp_eq_tsum ℂ]
  apply tsum_eq_sum
  intro i hi
  rw [pow_eq_zero_of_le (le_of_not_gt (mt Finset.mem_range.mpr hi)) hn,smul_zero]

private theorem exp_fixed (hX : IsNilpotent X) (σ : ℂ ≃+* ℂ) (hs : σ.mapMatrix X = X) :
    σ.mapMatrix (exp X) = exp X := by
  obtain ⟨n,hn⟩ := hX
  rw [finite_exp hn,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hp : σ.mapMatrix (X^i) = X^i := by rw [map_pow,hs]
  ext j k
  change σ ((i.factorial:ℂ)⁻¹ * (X^i) j k) = (i.factorial:ℂ)⁻¹ * (X^i) j k
  rw [map_mul,map_inv₀,map_natCast,show σ ((X^i) j k) = (X^i) j k from congrArg (fun A : Mat r => A j k) hp]

private theorem exp_tail (hX : IsNilpotent X) : ∃ A : Mat r, exp X = 1 + X + A * X^2 := by
  obtain ⟨n,hn⟩ := hX
  let A := ∑ i ∈ Finset.range n, ((2+i).factorial:ℂ)⁻¹ • X^i
  refine ⟨A,?_⟩
  rw [finite_exp (pow_eq_zero_of_le (Nat.le_add_left n 2) hn),Finset.sum_range_add]
  congr 1
  · simp [Finset.sum_range_succ]
  unfold A
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_mul_assoc,← pow_add,add_comm i 2]

private theorem smaller {n : ℕ} (hn : 0 < n) (hX : X^(n+1) = 0) :
    (exp (-X) * (1+X) - 1)^n = 0 := by
  obtain ⟨A,hA⟩ := exp_tail (IsNilpotent.neg ⟨_,hX⟩)
  let Y := exp (-X) * (1+X) - 1
  have hXY : Commute X Y :=
    (((Commute.refl X).neg_right.exp_right).mul_right
      ((Commute.one_right _).add_right (Commute.refl X))).sub_right (Commute.one_right _)
  let B := A * (1+X) - 1
  have he : Y = B * X^2 := by
    unfold Y B
    rw [hA]
    noncomm_ring
  have hp (k : ℕ) : Y^k = B^k * X^(2*k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ,ih,mul_assoc,(hXY.pow_left _).eq,he,← mul_assoc,← mul_assoc,← pow_succ,mul_assoc,
        ← pow_add,show 2+2*k = 2*(k+1) by omega]
  rw [show exp (-X) * (1+X) - 1 = Y from rfl,hp,pow_eq_zero_of_le (by omega : n+1 ≤ 2*n) hX,mul_zero]

theorem exists_nilpotent_log (hX : IsNilpotent X) :
    ∃ N : Mat r, IsNilpotent N ∧ exp N = 1+X ∧ (∀ A, Commute A X → Commute A N) ∧
      ∀ σ : ℂ ≃+* ℂ, σ.mapMatrix X = X → σ.mapMatrix N = N := by
  obtain ⟨n,hn⟩ := hX
  have hh : X^(n+1) = 0 := pow_eq_zero_of_le (Nat.le_succ n) hn
  clear hn
  induction n generalizing X with
  | zero =>
    have he : X = 0 := by simpa using hh
    exact ⟨0,⟨1,by simp⟩,by simp [he],fun _ _ => Commute.zero_right _,fun _ _ => map_zero _⟩
  | succ n ih =>
    let Y := exp (-X) * (1+X) - 1
    have hy : Y^(n+1) = 0 := smaller (Nat.succ_pos _) hh
    obtain ⟨N,hN,hE,hc,hs⟩ := ih hy
    have hu (A : Mat r) (ha : Commute A X) : Commute A N := hc _
      ((ha.neg_right.exp_right.mul_right ((Commute.one_right _).add_right ha)).sub_right (Commute.one_right _))
    have hXN := hu X (Commute.refl X)
    refine ⟨X+N,hXN.isNilpotent_add ⟨_,hh⟩ hN,?_,fun A ha => ha.add_right (hu A ha),fun σ hσ => ?_⟩
    · rw [Matrix.exp_add_of_commute _ _ hXN,hE,show 1+Y = exp (-X) * (1+X) by simp [Y],
        ← mul_assoc,← Matrix.exp_add_of_commute _ _ (Commute.refl X).neg_right,add_neg_cancel,exp_zero,one_mul]
    have hfix : σ.mapMatrix Y = Y := by
      unfold Y
      rw [map_sub,map_mul,map_add,map_one,hσ,exp_fixed (IsNilpotent.neg ⟨_,hh⟩) σ (by rw [map_neg,hσ])]
    rw [map_add,hσ,hs σ hfix]

end ZilberPink.Coordinates.HodgeMinors
