import ZilberPink.YFInvariant

/-!
# The two angular boundary values of an end metric

If a power of A is unipotent, write that power as
1 + N. Summing the first m Gram matrices makes the
difference between the boundary values telescope.
-/

namespace ZilberPink.Energy.Hermitian

open Matrix Set
open scoped Matrix.Norms.Elementwise ComplexOrder

variable {r : ℕ}

structure Peripheral (A : Mat r) where
  unit : IsUnit A
  m : ℕ
  pos : 0 < m
  n : ℕ
  length : 0 < n
  nil : (A ^ m - 1) ^ n = 0

namespace Peripheral

variable {A : Mat r} (P : Peripheral A)

noncomputable def N := A ^ P.m - 1

theorem commutes : Commute P.N A := (Commute.pow_self A P.m).sub_left (Commute.one_left A)

noncomputable def D : Mat r := ∑ j ∈ Finset.range P.m, (A ^ j)ᴴ * A ^ j

theorem pos_D : P.D.PosDef :=
  Matrix.posDef_sum ⟨0, Finset.mem_range.mpr P.pos⟩ fun j _ =>
    Matrix.PosDef.conjTranspose_mul_self _ (Matrix.mulVec_injective_iff_isUnit.mpr (P.unit.pow j))

theorem pos_pull : (pull A P.D).PosDef :=
  P.pos_D.conjTranspose_mul_mul_same (Matrix.mulVec_injective_iff_isUnit.mpr P.unit)

noncomputable def step := pull A P.D - P.D

theorem step_eq : P.step = P.Nᴴ + P.N + P.Nᴴ * P.N := by
  let f := fun j : ℕ => (A ^ j)ᴴ * A ^ j
  have h : pull A P.D = ∑ j ∈ Finset.range P.m, f (j + 1) := by
    rw [D, map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [pull_gram, ← pow_succ]
  have he := (Finset.sum_range_succ f P.m).symm.trans (Finset.sum_range_succ' f P.m)
  change P.D + f P.m = _ at he
  have hs : P.step = f P.m - f 0 := by
    unfold step
    rw [h]
    grind
  rw [hs]
  dsimp only [f]
  rw [show A ^ P.m = 1 + P.N by unfold N; abel]
  simp only [pow_zero, conjTranspose_one, conjTranspose_add, add_mul, mul_add, one_mul, mul_one]
  abel

noncomputable def angular (v : ℝ) : Mat r := P.D + v • P.step

@[simp] theorem angular_zero : P.angular 0 = P.D := by simp [angular]

@[simp] theorem angular_one : P.angular 1 = pull A P.D := by simp [angular, step]

theorem pos_angular {v : ℝ} (hv : v ∈ Icc 0 1) : (P.angular v).PosDef := by
  rcases hv.1.eq_or_lt with rfl | h₁
  · rw [angular_zero]
    exact P.pos_D
  rcases hv.2.eq_or_lt with rfl | h₂
  · rw [angular_one]
    exact P.pos_pull
  have h : P.angular v = (1 - v) • P.D + v • pull A P.D := by
    rw [angular, step, sub_smul, smul_sub, one_smul]
    abel
  rw [h]
  exact (P.pos_D.smul (sub_pos.mpr h₂)).add (P.pos_pull.smul h₁)

end Peripheral
end ZilberPink.Energy.Hermitian
