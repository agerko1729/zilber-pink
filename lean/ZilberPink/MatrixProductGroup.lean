import ZilberPink.MatrixWords
import ZilberPink.RationalEquations

/-!
# The invertible part of the affine closure of matrix products

Invertible elements have their inverses in the closure by the
ascending chain condition on vanishing ideals. Invariance
under field automorphisms then gives rational equations.
-/

namespace ZilberPink.Coordinates.MatrixWords

open Set

variable {r : ℕ} {ι : Type*} {G : ι → Set (Mat r)} {A : Mat r}

theorem affine_products_inv (hA : A ∈ affine (products G)) (hd : A.det ≠ 0) :
    A⁻¹ ∈ affine (products G) := by
  let S := affine (products G)
  let T := fun n : ℕ => (fun B => A ^ n * B) '' S
  have hm (n) : T (n + 1) ⊆ T n := by
    rintro _ ⟨B, hB, rfl⟩
    exact ⟨A * B, affine_products_mul hA hB, by simp only [pow_succ, mul_assoc]⟩
  obtain ⟨I, ⟨n, rfl⟩, hmax⟩ := exists_maximal_of_wellFoundedGT
    (fun I => ∃ n, vanishing (T n) = I) ⟨vanishing (T 0), 0, rfl⟩
  have hle : vanishing (T n) ≤ vanishing (T (n + 1)) :=
    vanishing_le_iff.mpr ((hm n).trans (subset_affine _))
  have hs : T n ⊆ affine (T (n + 1)) := vanishing_le_iff.mp (hmax ⟨n + 1, rfl⟩ hle)
  have hn : A ^ n ∈ affine (T (n + 1)) :=
    hs ⟨1, subset_affine _ (one_mem_products G), mul_one _⟩
  let B := A⁻¹ * (A ^ n)⁻¹
  have hd' : IsUnit (A ^ n).det := by rw [Matrix.det_pow]; exact (isUnit_iff_ne_zero.mpr hd).pow n
  have he : B * A ^ n = A⁻¹ := by rw [show B = A⁻¹ * (A ^ n)⁻¹ from rfl, mul_assoc, Matrix.nonsing_inv_mul _ hd', mul_one]
  have hf : B * A ^ (n + 1) = 1 := by rw [pow_succ, ← mul_assoc, he, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd)]
  intro p hp
  obtain ⟨q, hq⟩ := pull_left B p
  rw [← he, ← hq]
  apply hn
  rintro _ ⟨C, hC, rfl⟩
  rw [hq, ← mul_assoc, hf, one_mul]
  exact hC p hp

def groupClosure (G : ι → Set (Mat r)) : Set (Mat r) :=
  {A | A.det ≠ 0 ∧ A ∈ affine (products G)}

theorem det_map_aut (σ : ℂ ≃+* ℂ) (hd : A.det ≠ 0) : (A.map σ).det ≠ 0 := by
  change (σ.mapMatrix A).det ≠ 0
  rw [← σ.map_det]
  simpa using hd

theorem rational_groupClosure (hs : ∀ (σ : ℂ ≃+* ℂ), ∀ T ∈ products G, T.map σ ∈ products G) :
    RationalGroup (groupClosure G) := by
  have hσ (σ : ℂ ≃+* ℂ) (T) (hT : T ∈ groupClosure G) : T.map σ ∈ groupClosure G := by
    refine ⟨det_map_aut σ hT.1, fun p hp => ?_⟩
    have he (U : Mat r) : eval (U.map σ) p = σ (eval U (p.map σ.symm.toRingHom)) :=
      eval_map_matrix_aut _ _ _
    rw [he, hT.2 _ (fun U hU => ?_), map_zero]
    apply σ.injective
    rw [map_zero, ← he]
    exact hp _ (hs σ U hU)
  constructor
  · apply exists_rational_matrix_equations (E := {p | ∀ A ∈ products G, eval A p = 0}) hσ
    rfl
  · exact ⟨by simp, subset_affine _ (one_mem_products G)⟩
  · intro A hA B hB
    exact ⟨by rw [Matrix.det_mul]; exact mul_ne_zero hA.1 hB.1, affine_products_mul hA.2 hB.2⟩
  · intro A hA
    have hu := isUnit_iff_ne_zero.mpr hA.1
    exact ⟨A⁻¹, ⟨(A.isUnit_nonsing_inv_det hu).ne_zero, affine_products_inv hA.2 hA.1⟩,
      A.mul_nonsing_inv hu, A.nonsing_inv_mul hu⟩

theorem groupClosure_le {S : Set (Mat r)} (hS : RationalGroup S) (h : ∀ i, G i ⊆ S) :
    groupClosure G ⊆ S := by
  have hw : products G ⊆ S := by
    apply iUnion_subset
    intro l
    induction l with
    | nil => exact singleton_subset_iff.mpr hS.one_mem
    | cons i l ih =>
      rintro _ ⟨A, hA, B, hB, rfl⟩
      exact hS.mul_mem _ (h i hA) _ (ih hB)
  obtain ⟨E, he⟩ := hS.equations
  rw [he] at hw ⊢
  rintro T ⟨hd, hT⟩
  refine ⟨hd, fun p hp => ?_⟩
  rw [MvPolynomial.eval₂_eq_eval_map]
  apply hT
  intro A hA
  simpa only [eval, MvPolynomial.eval₂_eq_eval_map] using (hw hA).2 p hp

end ZilberPink.Coordinates.MatrixWords
