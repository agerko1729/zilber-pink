import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Instances.Matrix
import ZilberPink.Residue

/-!
# Matrix bounds and stability of independent columns

Cofactors control the inverse of a moderate matrix when the
reciprocal determinant is moderate. If a rectangular matrix has
a moderate left inverse, negligible changes to its entries preserve
linear independence of its columns eventually. Indeed the product
with that left inverse converges to the identity.
-/

namespace ZilberPink.Precision

open Filter
open scoped Topology

variable {l : Filter ℕ} {u : ℕ → ℕ} {g : ℝ} (hu : 0 ≤ g ∧ Tendsto u l atTop)
variable {I J K : Type*}

include hu

section Products

variable [Fintype J] {A : ℕ → Matrix I J ℂ} {B : ℕ → Matrix J K ℂ}

theorem moderate_matMul (hA : ∀ i j, Moderate l u g (fun n => A n i j))
    (hB : ∀ j k, Moderate l u g (fun n => B n j k)) (i : I) (k : K) :
    Moderate l u g (fun n => (A n * B n) i k) := by
  simp only [Matrix.mul_apply]
  exact Moderate.sum hu Finset.univ (fun j _ => (hA i j).mul hu (hB j k))

theorem negligible_matMul_right (hA : ∀ i j, Moderate l u g (fun n => A n i j))
    (hB : ∀ j k, Negligible l u g (fun n => B n j k)) (i : I) (k : K) :
    Negligible l u g (fun n => (A n * B n) i k) := by
  simp only [Matrix.mul_apply]
  exact Negligible.sum hu Finset.univ (fun j _ => (hA i j).mul_negligible hu (hB j k))

theorem negligible_matMul_left (hA : ∀ i j, Negligible l u g (fun n => A n i j))
    (hB : ∀ j k, Moderate l u g (fun n => B n j k)) (i : I) (k : K) :
    Negligible l u g (fun n => (A n * B n) i k) := by
  simp only [Matrix.mul_apply]
  exact Negligible.sum hu Finset.univ (fun j _ => (hA i j).mul_moderate hu (hB j k))

end Products

section Inverse

variable [Fintype I] [DecidableEq I] {A : ℕ → Matrix I I ℂ}

theorem moderate_det (hA : ∀ i j, Moderate l u g (fun n => A n i j)) :
    Moderate l u g (fun n => (A n).det) := by
  simp only [Matrix.det_apply']
  apply Moderate.sum hu Finset.univ
  intro σ _
  apply Moderate.mul hu (moderate_const hu _)
  exact Moderate.prod hu Finset.univ (fun i _ => hA (σ i) i)

theorem moderate_adjugate (hA : ∀ i j, Moderate l u g (fun n => A n i j)) (i j : I) :
    Moderate l u g (fun n => (A n).adjugate i j) := by
  simp only [Matrix.adjugate_apply]
  apply moderate_det hu
  intro a b
  simp only [Matrix.updateRow_apply]
  by_cases he : a = j
  · simp only [if_pos he]
    exact moderate_const hu _
  · simp only [if_neg he]
    exact hA a b

/-- This bounds the entries of the totalized matrix inverse.
Invertibility, when needed, is a separate hypothesis. -/
theorem moderate_inv (hA : ∀ i j, Moderate l u g (fun n => A n i j))
    (hdet : Moderate l u g (fun n => (A n).det⁻¹)) (i j : I) :
    Moderate l u g (fun n => (A n)⁻¹ i j) := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]
  exact hdet.mul hu (moderate_adjugate hu hA i j)

end Inverse

section Perturbation

variable [Fintype I] [DecidableEq J]
variable {A B : ℕ → Matrix I J ℂ} {L : ℕ → Matrix J I ℂ}

/-- The original left inverse multiplied by the perturbed matrix
converges to the identity. -/
theorem tendsto_left_mul (hL : ∀ i j, Moderate l u g (fun n => L n i j))
    (hLA : ∀ᶠ n in l, L n * A n = 1) (hdiff : ∀ i j, Negligible l u g (fun n => B n i j - A n i j)) :
    Tendsto (fun n => L n * B n) l (𝓝 1) := by
  have ht : Tendsto (fun n => L n * (B n - A n)) l (𝓝 0) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    exact (negligible_matMul_right hu (B := fun n => B n - A n) hL hdiff i j).tendsto_zero hu
  have he : (fun n => L n * (B n - A n) + 1) =ᶠ[l] (fun n => L n * B n) := by
    filter_upwards [hLA] with n hn
    rw [Matrix.mul_sub, hn, sub_add_cancel]
  simpa only [zero_add] using (ht.add_const 1).congr' he

theorem eventually_linearIndependent [Fintype J] (hL : ∀ i j, Moderate l u g (fun n => L n i j))
    (hLA : ∀ᶠ n in l, L n * A n = 1) (hdiff : ∀ i j, Negligible l u g (fun n => B n i j - A n i j)) :
    ∀ᶠ n in l, LinearIndependent ℂ (B n).col := by
  have ht := tendsto_left_mul hu hL hLA hdiff
  have hc : Continuous (fun C : Matrix J J ℂ => C.det) := continuous_id.matrix_det
  have he : ∀ᶠ C : Matrix J J ℂ in 𝓝 1, C.det ≠ 0 := hc.continuousAt.eventually_ne (by simp)
  filter_upwards [ht.eventually he] with n hn
  apply LinearIndependent.of_comp (L n).mulVecLin
  exact Matrix.linearIndependent_cols_of_det_ne_zero hn

end Perturbation
end ZilberPink.Precision
