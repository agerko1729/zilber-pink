import Mathlib.Algebra.Group.Pointwise.Set.Basic
import ZilberPink.PointGroup

/-!
# Matrix products and affine polynomial closure

Matrix multiplication by a fixed factor preserves polynomial
equations by substitution. The affine closure of all products
is closed under multiplication.
-/

namespace ZilberPink.Coordinates.MatrixWords

open Set
open scoped Pointwise

variable {r : ℕ} {ι : Type*}

abbrev Pol (r : ℕ) := MvPolynomial (Fin r × Fin r) ℂ

noncomputable def eval (A : Mat r) : Pol r →+* ℂ := MvPolynomial.eval (fun ij => A ij.1 ij.2)

/-- Complex affine Zariski closure in the space of all matrices. -/
def affine (S : Set (Mat r)) : Set (Mat r) :=
  {A | ∀ p, (∀ B ∈ S, eval B p = 0) → eval A p = 0}

/-- Products with factors in the indicated sets, in list order. -/
def word (G : ι → Set (Mat r)) : List ι → Set (Mat r)
  | [] => {1}
  | i :: l => G i * word G l

def products (G : ι → Set (Mat r)) : Set (Mat r) := ⋃ l, word G l

noncomputable def vanishing (S : Set (Mat r)) : Ideal (Pol r) :=
  ⨅ A ∈ S, RingHom.ker (eval A)

variable {S T : Set (Mat r)} {A B : Mat r} {G : ι → Set (Mat r)}

theorem mem_vanishing (p : Pol r) : p ∈ vanishing S ↔ ∀ A ∈ S, eval A p = 0 := by
  simp only [vanishing, Ideal.mem_iInf, RingHom.mem_ker]

theorem subset_affine (S : Set (Mat r)) : S ⊆ affine S := fun A hA _ h => h A hA

theorem affine_mono (h : S ⊆ T) : affine S ⊆ affine T :=
  fun _ hA p hp => hA p fun B hB => hp B (h hB)

theorem affine_subset (h : S ⊆ affine T) : affine S ⊆ affine T :=
  fun _ hA p hp => hA p fun _ hB => h hB p hp

theorem vanishing_le_iff : vanishing T ≤ vanishing S ↔ S ⊆ affine T := by
  constructor
  · exact fun h A hA p hp => (mem_vanishing p).mp (h ((mem_vanishing p).mpr hp)) A hA
  · exact fun h p hp => (mem_vanishing p).mpr fun _ hA => h hA p ((mem_vanishing p).mp hp)

theorem one_mem_products (G : ι → Set (Mat r)) : 1 ∈ products G :=
  mem_iUnion.mpr ⟨[], rfl⟩

theorem subset_products (G : ι → Set (Mat r)) (i : ι) : G i ⊆ products G :=
  fun A hA => mem_iUnion.mpr ⟨[i], A, hA, 1, rfl, mul_one _⟩

theorem word_append (G : ι → Set (Mat r)) (l k : List ι) :
    word G (l ++ k) = word G l * word G k := by
  induction l with
  | nil => exact (one_mul (word G k)).symm
  | cons i l ih => simp only [List.cons_append, word, ih, mul_assoc]

theorem products_mul (hA : A ∈ products G) (hB : B ∈ products G) : A * B ∈ products G := by
  obtain ⟨l, hl⟩ := mem_iUnion.mp hA
  obtain ⟨k, hk⟩ := mem_iUnion.mp hB
  exact mem_iUnion.mpr ⟨l ++ k, (word_append G l k).symm ▸ mul_mem_mul hl hk⟩

private theorem pull (F : Mat r → Mat r) (h : ∀ i j, ∃ p : Pol r, ∀ A, eval A p = F A i j)
    (p : Pol r) : ∃ q : Pol r, ∀ A, eval A q = eval (F A) p := by
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨MvPolynomial.C c, fun _ => by simp [eval]⟩
  | add p q hp hq =>
    obtain ⟨u, hu⟩ := hp
    obtain ⟨v, hv⟩ := hq
    exact ⟨u + v, fun A => by rw [map_add, map_add, hu, hv]⟩
  | mul_X p i hp =>
    obtain ⟨u, hu⟩ := hp
    obtain ⟨v, hv⟩ := h i.1 i.2
    refine ⟨u * v, fun A => ?_⟩
    rw [map_mul, map_mul, hu, hv]
    simp only [eval, MvPolynomial.eval_X]

theorem pull_left (A : Mat r) (p : Pol r) : ∃ q : Pol r, ∀ B, eval B q = eval (A * B) p := by
  refine pull _ (fun i j => ?_) p
  exact ⟨∑ k, MvPolynomial.C (A i k) * MvPolynomial.X (k, j), fun B => by simp [eval, Matrix.mul_apply]⟩

theorem pull_right (B : Mat r) (p : Pol r) : ∃ q : Pol r, ∀ A, eval A q = eval (A * B) p := by
  refine pull _ (fun i j => ?_) p
  exact ⟨∑ k, MvPolynomial.X (i, k) * MvPolynomial.C (B k j), fun A => by simp [eval, Matrix.mul_apply]⟩

theorem mul_mem_affine (hA : A ∈ affine S) (hB : B ∈ affine T) : A * B ∈ affine (S * T) := by
  intro p hp
  obtain ⟨q, hq⟩ := pull_left A p
  rw [← hq]
  apply hB
  intro M hM
  obtain ⟨s, hs⟩ := pull_right M p
  rw [hq, ← hs]
  exact hA s fun X hX => (hs X).trans (hp _ (mul_mem_mul hX hM))

theorem affine_products_mul (hA : A ∈ affine (products G)) (hB : B ∈ affine (products G)) :
    A * B ∈ affine (products G) := by
  apply affine_mono _ (mul_mem_affine hA hB)
  rintro _ ⟨X, hX, Y, hY, rfl⟩
  exact products_mul hX hY

end ZilberPink.Coordinates.MatrixWords
