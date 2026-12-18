import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.Analysis.Complex.Basic

/-!
# Column vectors for the left action on matrices

We flatten a matrix into a vector indexed by pairs. The column
index is unchanged by the action.
-/

namespace ZilberPink.Stack

variable {I : Type}

/-- The second index separates the copies of the representation. -/
def flatten : Matrix I I ℂ ≃ₗ[ℂ] (I × I → ℂ) where
  toFun X a := X a.1 a.2
  invFun v a b := v (a, b)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [DecidableEq I]

def block (T : Matrix I I ℂ) : Matrix (I × I) (I × I) ℂ :=
  fun a b => if a.2 = b.2 then T a.1 b.1 else 0

theorem block_one : block (1 : Matrix I I ℂ) = 1 := by
  ext ⟨i, j⟩ ⟨k, l⟩
  by_cases h : j = l <;> simp [block, Matrix.one_apply, h]

variable [Fintype I]

theorem block_mulVec (A X : Matrix I I ℂ) :
    (block A).mulVec (flatten X) = flatten (A * X) := by
  ext ⟨i, j⟩
  change (∑ a : I × I, (if j = a.2 then A i a.1 else 0) * X a.1 a.2) =
    ∑ k, A i k * X k j
  rw [Fintype.sum_prod_type]
  simp

theorem block_mul (A B : Matrix I I ℂ) : block (A * B) = block A * block B := by
  ext ⟨i, j⟩ ⟨k, l⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  by_cases h : j = l <;> simp [block, h, Matrix.mul_apply]

omit [DecidableEq I] in
/-- An injective action takes independent columns to independent columns
and detects invariance of their span by equality of column spaces. -/
theorem transport_columns {k : ℕ} (L : Matrix I I ℂ) (A : Matrix I (Fin k) ℂ)
    (hi : Function.Injective L.mulVec) (ha : LinearIndependent ℂ A.col) :
    LinearIndependent ℂ (L * A).col ∧
      (Submodule.span ℂ (Set.range A.col) = Submodule.span ℂ (Set.range (L * A).col) ↔
        ∀ X ∈ Submodule.span ℂ (Set.range A.col),
          L.mulVec X ∈ Submodule.span ℂ (Set.range A.col)) := by
  let U := Submodule.span ℂ (Set.range A.col)
  let f := L.mulVecLin
  have he : (L * A).col = f ∘ A.col := rfl
  have heq : Submodule.span ℂ (Set.range (L * A).col) = U.map f := by
    rw [he, Set.range_comp, Submodule.map_span]
  refine ⟨he.symm ▸ ha.map' f (LinearMap.ker_eq_bot.mpr hi), ?_⟩
  rw [heq]
  change U = U.map f ↔ ∀ X ∈ U, f X ∈ U
  constructor
  · intro h X hx
    exact h.ge ⟨X, hx, rfl⟩
  · intro h
    apply le_antisymm
    · let g := (f.comp U.subtype).codRestrict U (fun x => h x x.property)
      have hinj : Function.Injective g := fun _ _ he' => Subtype.ext (hi (congrArg Subtype.val he'))
      intro X hx
      obtain ⟨y, hy⟩ := LinearMap.surjective_of_injective hinj ⟨X, hx⟩
      exact ⟨_, y.property, congrArg Subtype.val hy⟩
    · rintro _ ⟨X, hx, rfl⟩
      exact h X hx

end ZilberPink.Stack
