import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.Analysis.Complex.Basic

/-!
# Transporting a splitting on a subspace

Suppose two invertible operators preserve an upper and a lower
filtration step respectively. If both transport U into W and the
dimensions match, stability of U under splitting passes to W.
-/

namespace ZilberPink.Coordinates.Tensor

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Left multiplication on square matrices. -/
noncomputable def left (A : Matrix I I ℂ) : Matrix I I ℂ →ₗ[ℂ] Matrix I I ℂ where
  toFun X := A * X
  map_add' _ _ := mul_add ..
  map_smul' _ _ := by simp

theorem left_injective {A C : Matrix I I ℂ} (h : C * A = 1) :
    Function.Injective (left A) := by
  intro x y he
  change A * x = A * y at he
  simpa only [← mul_assoc, h, one_mul] using congrArg (fun z => C * z) he

/-- Keep only the indicated rows. -/
noncomputable def keep (P : I → Prop) [DecidablePred P] :
    Matrix I I ℂ →ₗ[ℂ] Matrix I I ℂ where
  toFun X i j := if P i then X i j else 0
  map_add' X Y := by
    ext i j
    change (if P i then X i j + Y i j else 0) =
      (if P i then X i j else 0) + (if P i then Y i j else 0)
    split <;> simp
  map_smul' c X := by
    ext i j
    change (if P i then _ else 0) = c * (if P i then _ else 0)
    split <;> simp

theorem transfer_cut (P : I → Prop) [DecidablePred P]
    (U W : Submodule ℂ (Matrix I I ℂ)) (A B D : Matrix I I ℂ)
    (ha : Function.Injective (left A)) (hb : Function.Injective (left B))
    (hd : Function.Injective (left D))
    (hA : ∀ X ∈ U, A * X ∈ W) (hB : ∀ X ∈ U, B * X ∈ W) (hD : ∀ X ∈ W, D * X ∈ U)
    (ha' : ∀ i j, P i → ¬P j → A i j = 0)
    (hb' : ∀ i j, ¬P i → P j → B i j = 0)
    (hU : ∀ X ∈ U, keep P X ∈ U) : ∀ X ∈ W, keep P X ∈ W := by
  let L := (left A).comp (LinearMap.id - keep P) + (left B).comp (keep P)
  have he (X) : L X = A * (X - keep P X) + B * keep P X := rfl
  have he' (X) : keep P (L X) = B * keep P X := by
    ext i j
    change (if P i then (L X) i j else 0) = _
    by_cases h : P i
    · have hz : (A * (X - keep P X)) i j = 0 := by
        apply Finset.sum_eq_zero
        intro k _
        change A i k * (X k j - (if P k then X k j else 0)) = 0
        by_cases hk : P k
        · simp [hk]
        · rw [ha' i k h hk, zero_mul]
      rw [if_pos h, he, Matrix.add_apply, hz, zero_add]
    · rw [if_neg h]
      symm
      apply Finset.sum_eq_zero
      intro k _
      change B i k * (if P k then X k j else 0) = 0
      by_cases hk : P k
      · rw [hb' i k h hk, zero_mul]
      · simp [hk]
  have hL : Function.Injective L := by
    intro x y hxy
    have heq : keep P x = keep P y := hb ((he' x).symm.trans ((congrArg (keep P) hxy).trans (he' y)))
    rw [he, he, heq] at hxy
    exact sub_left_inj.mp (ha (add_right_cancel hxy))
  have hmap (X) (hx : X ∈ U) : L X ∈ W := by
    rw [he]
    exact W.add_mem (hA _ (U.sub_mem hx (hU X hx))) (hB _ (hU X hx))
  let M : U →ₗ[ℂ] U := ((left D).comp (L.comp U.subtype)).codRestrict U
    (fun x => hD _ (hmap _ x.property))
  have hi : Function.Injective M := fun x y heq =>
    Subtype.ext (hL (hd (congrArg Subtype.val heq)))
  intro x hx
  obtain ⟨y, hy⟩ := LinearMap.surjective_of_injective hi ⟨_, hD x hx⟩
  have hm : L y = x := hd (congrArg Subtype.val hy)
  rw [← hm, he']
  exact hB _ (hU _ y.property)

end ZilberPink.Coordinates.Tensor
