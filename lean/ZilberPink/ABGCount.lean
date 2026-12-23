import ZilberPink.ABGMeasure
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.GroupTheory.Index
import Mathlib.Algebra.BigOperators.Fin

/-!
# Measurement laws for filtered finite groups

The size of a finite group is its log cardinality. Evaluation
on a grade may have smaller image than the corresponding
grade of the full target. A compatible filtered map gives
the required inclusion.
-/

/-!
## Finite filtrations and logarithmic cardinality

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

/-! ## Kernel bounds and finite measurements -/

namespace ZilberPink.DyadicOrbit

noncomputable section

variable {b q : ℕ} {X Y : Fin b → Type} [∀ j, AddCommGroup (X j)] [∀ j, AddCommGroup (Y j)]

variable {G : Type} [AddCommGroup G] (S : Filtration G X)

theorem Filtration.range_le_of_commutes {K : Type} [AddCommGroup K] (T : Filtration K Y)
    (f : G →+ K) (j : Fin b) (u : X j →+ Y j)
    (hj : ∀ v : S.stage j.succ, f v ∈ T.stage j.succ)
    (he : ∀ v, u (S.project j v) = T.project j ⟨f v,hj v⟩) :
    (u.comp (S.project j)).range ≤ (T.project j).range := by
  rintro _ ⟨v,rfl⟩
  exact ⟨⟨f v,hj v⟩,(he v).symm⟩

variable [Finite G] [∀ j, Finite (X j)] [∀ j, Finite (Y j)]

theorem Filtration.kernel_bound (u : Fin q → ∀ j, X j →+ Y j)
    (h : ∀ j, Function.Injective (fun x : X j => fun i => u i j x)) :
    logCard G ≤ ∑ i, ∑ j, logCard ((u i j).comp (S.project j)).range := by
  rw [S.size_eq,Finset.sum_comm]
  apply Finset.sum_le_sum
  intro j _
  let W := fun i => ((u i j).comp (S.project j)).range
  have he (v : (S.project j).range) (i) : u i j v.val ∈ W i := by
    obtain ⟨x,hx⟩ := v.property
    exact ⟨x,congrArg (u i j) hx⟩
  let f : (S.project j).range → (∀ i, W i) := fun v i => ⟨_,he v i⟩
  have hf : Function.Injective f := by
    intro x y he
    exact Subtype.ext (h j (funext fun i => congrArg Subtype.val (congrFun he i)))
  exact (logCard_le hf).trans_eq (logCard_pi (fun i => W i))

def finiteMeasurements {H : Fin q → Type} [∀ i, AddCommGroup (H i)] [∀ i, Finite (H i)]
    (T : ∀ i, Filtration (H i) Y) (V : Fin q → ∀ j, AddSubgroup (Y j))
    (hv : ∀ i j, V i j ≤ ((T i).project j).range) : Measurements q X Y where
  source := logCard G
  push j u := logCard (u.comp (S.project j)).range
  admissible _ := Set.univ
  kernel f _ h := S.kernel_bound f h
  evaluation i j := logCard (V i j)
  target i := logCard (H i)
  grade i := by
    rw [(T i).size_eq]
    refine Finset.sum_le_sum fun j _ => ?_
    exact logCard_le (Set.inclusion_injective (hv i j))


end
end ZilberPink.DyadicOrbit
