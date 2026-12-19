import ZilberPink.ABGMeasure
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.GroupTheory.Index
import Mathlib.Algebra.BigOperators.Fin

/-!
# Finite filtrations and logarithmic cardinality

Every grade is the image of the next subgroup under a map
whose kernel is the previous subgroup. The size of the
whole group is the sum of the sizes of these images.
-/

namespace ZilberPink.DyadicOrbit

noncomputable section

variable {b q : ℕ} {X Y : Fin b → Type} [∀ j, AddCommGroup (X j)] [∀ j, AddCommGroup (Y j)]

def logCard (G : Type) := Real.log (Nat.card G : ℝ)

theorem logCard_le {U W : Type} [Finite U] [Finite W] [Nonempty U] {f : U → W} (h : Function.Injective f) :
    logCard U ≤ logCard W :=
  Real.log_le_log (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_le.mpr (Nat.card_le_card_of_injective _ h))

theorem logCard_pi (U : Fin q → Type) [∀ i, Finite (U i)] [∀ i, Nonempty (U i)] :
    logCard (∀ i, U i) = ∑ i, logCard (U i) := by
  unfold logCard
  rw [Nat.card_pi,Nat.cast_prod,Real.log_prod]
  exact fun _ _ => (Nat.cast_pos.mpr Nat.card_pos : (0 : ℝ) < _).ne'

structure Filtration (G : Type) [AddCommGroup G] (X : Fin b → Type) [∀ j, AddCommGroup (X j)] where
  stage : Fin (b+1) → AddSubgroup G
  first : stage 0 = ⊥
  last : stage (Fin.last b) = ⊤
  increasing : ∀ j : Fin b, stage j.castSucc ≤ stage j.succ
  project : ∀ j : Fin b, stage j.succ →+ X j
  previous : ∀ j x, project j x = 0 ↔ x.val ∈ stage j.castSucc

namespace Filtration

variable {G : Type} [AddCommGroup G] (F : Filtration G X)

def kernelEquiv (j : Fin b) : (F.project j).ker ≃ F.stage j.castSucc where
  toFun x := ⟨x.val.val,(F.previous j _).mp x.property⟩
  invFun x := ⟨⟨x.val,F.increasing j x.property⟩,(F.previous j _).mpr x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem stage_count (j : Fin b) :
    Nat.card (F.stage j.castSucc) * Nat.card (F.project j).range = Nat.card (F.stage j.succ) := by
  rw [← Nat.card_congr (F.kernelEquiv j),← AddSubgroup.index_ker,AddSubgroup.card_mul_index]

variable [Finite G] [∀ j, Finite (X j)]

theorem stage_size (j : Fin b) :
    logCard (F.stage j.castSucc) + logCard (F.project j).range = logCard (F.stage j.succ) := by
  unfold logCard
  rw [← F.stage_count j,Nat.cast_mul,Real.log_mul]
  all_goals exact (Nat.cast_pos.mpr Nat.card_pos : (0 : ℝ) < _).ne'

theorem size_eq : logCard G = ∑ j, logCard (F.project j).range := by
  let v := fun i => logCard (F.stage i)
  have h₀ : v 0 = 0 := by simp [v,F.first,logCard]
  have h₁ : v (Fin.last b) = logCard G := by simp [v,F.last,logCard]
  have h := (Fin.sum_univ_castSucc v).symm.trans (Fin.sum_univ_succ v)
  rw [h₀,h₁,zero_add] at h
  have hh : ∀ j : Fin b, v j.succ = v j.castSucc + logCard (F.project j).range := fun j => (F.stage_size j).symm
  simp only [hh,Finset.sum_add_distrib] at h
  exact add_left_cancel h

end Filtration

end
end ZilberPink.DyadicOrbit
