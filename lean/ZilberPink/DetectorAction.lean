import ZilberPink.IntegralSpan
import ZilberPink.PluckerAction
import ZilberPink.Stack
import ZilberPink.TensorMatrix
import ZilberPink.TorusReal

/-!
# The action on the Plücker coordinates of a matrix space

Left multiplication on matrices acts on pairs of indices, fixing
the column index. Its tensor power acts on ordered minors and
preserves integral entries and real entries.
-/

namespace ZilberPink.Coordinates.Tensor

/-- Ordered row tuples in the flattened matrix space. -/
abbrev Word (r m k : ℕ) := Fin k → Slot r m × Slot r m

variable {r : ℕ} (m k : ℕ)

/-- Tensor power of the left action of the augmented representation. -/
noncomputable def rho (A : Mat r) : Matrix (Word r m k) (Word r m k) ℂ :=
  Plucker.power k (Stack.block (act m A))

@[simp] theorem rho_one : rho m k (1 : Mat r) = 1 := by
  rw [rho, act_one, Stack.block_one, Plucker.power_one]

theorem rho_mul (A B : Mat r) : rho m k (A * B) = rho m k A * rho m k B := by
  simp only [rho, act_mul, Stack.block_mul, Plucker.power_mul]

theorem rho_integral {A : Mat r} (hA : FixedSpan.Integral A) :
    FixedSpan.Integral (rho m k A) := by
  have hp : FixedSpan.Integral (pad A) := by
    intro i j
    cases i <;> cases j
    · exact ⟨1, Int.cast_one⟩
    · exact ⟨0, Int.cast_zero⟩
    · exact ⟨0, Int.cast_zero⟩
    · exact hA _ _
  have ha : FixedSpan.Integral (act m A) := Plucker.power_integral m hp
  apply Plucker.power_integral
  intro i j
  unfold Stack.block
  split
  · exact ha _ _
  · exact ⟨0, Int.cast_zero⟩

theorem rho_conj (A : Mat r) :
    rho m k (A.map (starRingEnd ℂ)) = (rho m k A).map (starRingEnd ℂ) := by
  ext i j
  simp only [rho, Plucker.power, act_conj, Matrix.map_apply, map_prod]
  apply Finset.prod_congr rfl
  intro l _
  by_cases h : (i l).2 = (j l).2 <;> simp [Stack.block, h]

theorem rho_real {A : Mat r} (hA : A.map (starRingEnd ℂ) = A) :
    (rho m k A).map (starRingEnd ℂ) = rho m k A := by
  rw [← rho_conj, hA]

/-- Entrywise continuity is preserved on any parameter set. -/
theorem rho_continuousOn {X : Type*} [TopologicalSpace X] {S : Set X} {A : X → Mat r}
    (hA : ∀ i j, ContinuousOn (fun t => A t i j) S) (i j : Word r m k) :
    ContinuousOn (fun t => rho m k (A t) i j) S := by
  have hp (u v : Option (Fin r)) : ContinuousOn (fun t => pad (A t) u v) S := by
    cases u <;> cases v
    · exact continuousOn_const
    · exact continuousOn_const
    · exact continuousOn_const
    · exact hA _ _
  unfold rho Plucker.power
  apply continuousOn_finsetProd
  intro l _
  unfold Stack.block
  split
  · exact continuousOn_finsetProd _ fun p _ => hp _ _
  · exact continuousOn_const

theorem rho_torusOperator_continuousOn (w : ℤ) (a : Fin r → ℤ) (B : Mat r) (i j : Word r m k) :
    ContinuousOn (fun t => rho m k (torusOperator w a B t) i j) {t : ℂ | ‖t‖ = 1} := by
  apply rho_continuousOn
  apply torusOperator_continuousOn
  rintro z hz rfl
  simp at hz

end ZilberPink.Coordinates.Tensor
