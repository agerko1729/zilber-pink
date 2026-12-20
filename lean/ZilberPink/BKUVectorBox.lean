import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A short simultaneous remainder

Reduce the multiples of an integral vector modulo a power of
an integer, recording only the leading digit of each residue.
-/

namespace ZilberPink.VectorBox

private def digit (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (x : ℤ) : Fin a where
  val := ((x % ((a:ℤ)*b)) / b).toNat
  isLt := by
    have h : x % ((a:ℤ)*b) / b < a :=
      (Int.ediv_lt_iff_lt_mul (by positivity)).mpr (Int.emod_lt_of_pos _ (by positivity))
    omega

private theorem same_digit (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (x y : ℤ)
    (h : digit a b ha hb x = digit a b ha hb y) :
    |x % ((a:ℤ)*b) - y % ((a:ℤ)*b)| < b := by
  let u := x % ((a:ℤ)*b)
  let v := y % ((a:ℤ)*b)
  have hu : 0 ≤ u := Int.emod_nonneg _ (by positivity)
  have hv : 0 ≤ v := Int.emod_nonneg _ (by positivity)
  have e : (u / b).toNat = (v / b).toNat := congrArg Fin.val h
  have eu := Int.ediv_nonneg hu (show (0:ℤ) ≤ b by positivity)
  have ev := Int.ediv_nonneg hv (show (0:ℤ) ≤ b by positivity)
  have ee : u / b = v / b := by omega
  have he := Int.emod_add_mul_ediv u (b:ℤ)
  have hf := Int.emod_add_mul_ediv v (b:ℤ)
  rw [ee] at he
  have h₁ := Int.emod_nonneg u (show (b:ℤ) ≠ 0 by positivity)
  have h₂ := Int.emod_nonneg v (show (b:ℤ) ≠ 0 by positivity)
  have h₃ := Int.emod_lt_of_pos u (show (0:ℤ) < b by positivity)
  have h₄ := Int.emod_lt_of_pos v (show (0:ℤ) < b by positivity)
  change |u-v| < b
  rw [abs_lt]
  omega

theorem exists_remainder {ι : Type} [Fintype ι] (a : ℕ) (ha : 0 < a) (v : ι → ℤ) :
    let b := a^(Fintype.card ι)
    ∃ (t : ℕ) (w z : ι → ℤ), 0 < t ∧ t ≤ b ∧
      (∀ i, |w i| < b) ∧ ∀ i, (t:ℤ)*v i = w i + ((a:ℤ)*b)*z i := by
  classical
  intro b
  have hb : 0 < b := pow_pos ha _
  let f (j : Fin (b+1)) (i : ι) := digit a b ha hb ((j.val:ℤ)*v i)
  have hc : Fintype.card (ι → Fin a) < Fintype.card (Fin (b+1)) := by simp [b]
  obtain ⟨j,k,hn,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f hc
  have hh : ∃ j k : Fin (b+1), j.val < k.val ∧ f j = f k := by
    rcases lt_or_gt_of_ne hn with h|h
    · exact ⟨j,k,h,he⟩
    · exact ⟨k,j,h,he.symm⟩
  obtain ⟨j,k,hjk,e⟩ := hh
  let M := (a:ℤ)*b
  let x i := (k.val:ℤ)*v i
  let y i := (j.val:ℤ)*v i
  refine ⟨k.val-j.val,fun i => x i % M - y i % M,fun i => x i / M - y i / M,
    by omega,by omega,fun i => same_digit a b ha hb _ _ (congrFun e.symm i),fun i => ?_⟩
  rw [Nat.cast_sub hjk.le,sub_mul]
  change x i - y i = (x i % M - y i % M) + M * (x i / M - y i / M)
  rw [mul_sub]
  have hx := Int.emod_add_mul_ediv (x i) M
  have hy := Int.emod_add_mul_ediv (y i) M
  omega

end ZilberPink.VectorBox
