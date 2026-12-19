import ZilberPink.NAPencil

/-!
# Opposite pairs of Hodge indices

Keep every occupied index and its two neighbors, symmetrized
under conjugation. The cuts above and below these indices
are permuted by the opposite-step involution.
-/

namespace ZilberPink.Coordinates.FixedPart

open Finset

variable {r : ℕ}

theorem sum_flip {w : ℤ} {J : Finset ℤ} (h : ∀ p ∈ J, w - p ∈ J) (f : ℤ → ℝ) :
    ∑ p ∈ J, f (w - p) = ∑ p ∈ J, f p := by
  refine Finset.sum_bij (fun p _ => w - p) h (by intro x _ y _ he; change w - x = w - y at he; omega) ?_ (fun _ _ => rfl)
  exact fun p hp => ⟨w - p, h p hp, sub_sub_cancel _ _⟩

structure Layers (w : ℤ) (a : Fin r → ℤ) where
  indices : Finset ℤ
  symm : ∀ p ∈ indices, w - p ∈ indices
  center : ∀ i, a i ∈ indices
  lower : ∀ i, a i - 1 ∈ indices
  upper : ∀ i, a i + 1 ∈ indices

theorem exists_layers (w : ℤ) (a : Fin r → ℤ) : Nonempty (Layers w a) := by
  let J := univ.biUnion (fun i => {a i, a i - 1, a i + 1})
  let K := J ∪ J.image (fun p => w - p)
  have h (i : Fin r) {p : ℤ} (hp : p ∈ ({a i, a i - 1, a i + 1} : Finset ℤ)) : p ∈ K :=
    mem_union_left _ (mem_biUnion.mpr ⟨i, mem_univ i, hp⟩)
  refine ⟨⟨K, ?_, fun i => h i (by simp), fun i => h i (by simp), fun i => h i (by simp)⟩⟩
  intro p hp
  rcases mem_union.mp hp with hp | hp
  · exact mem_union_right _ (mem_image_of_mem _ hp)
  obtain ⟨q, hq, rfl⟩ := mem_image.mp hp
  rw [sub_sub_cancel]
  exact mem_union_left _ hq

namespace Layers

variable {w : ℤ} {a : Fin r → ℤ} (J : Layers w a)

def edges : Finset ℤ := J.indices ∪ J.indices.image (fun p => p + 1)

theorem cut {p : ℤ} (hp : p ∈ J.indices) : p ∈ J.edges := mem_union_left _ hp

theorem cut_succ {p : ℤ} (hp : p ∈ J.indices) : p + 1 ∈ J.edges :=
  mem_union_right _ (mem_image_of_mem _ hp)

theorem flip (p : ℤ) (hp : p ∈ J.edges) : w + 1 - p ∈ J.edges := by
  rcases mem_union.mp hp with hp | hp
  · rw [show w + 1 - p = (w - p) + 1 by omega]
    exact J.cut_succ (J.symm p hp)
  obtain ⟨q, hq, rfl⟩ := mem_image.mp hp
  rw [show w + 1 - (q + 1) = w - q by omega]
  exact J.cut (J.symm q hq)

theorem sum_succ (f : ℤ → ℝ) (h : ∀ p, p - 1 ∉ J.indices → f p = 0) :
    ∑ p ∈ J.edges, f p = ∑ j ∈ J.indices, f (j + 1) := by
  have hk : J.indices.image (fun j => j + 1) ⊆ J.edges := subset_union_right
  rw [← sum_subset hk, sum_image]
  · exact fun _ _ _ _ h => add_right_cancel h
  · exact fun p _ hn => h p fun hp => hn (mem_image.mpr ⟨p - 1, hp, sub_add_cancel _ _⟩)

def weight (e : ℝ) (p : ℤ) : ℝ := if p ∈ J.indices then 1 + ((w : ℝ) - 2 * (p : ℝ)) * (2 * e) else 0

def coeff (e : ℝ) (p : ℤ) : ℝ := J.weight e p + J.weight e (p - 1)

noncomputable def pencil (e : ℝ) (he : 0 < e) : Pencil w a :=
  ⟨J.edges, J.coeff e, e, he, J.flip, fun i => ⟨J.cut (J.center i), J.cut_succ (J.center i)⟩⟩

theorem sum_coeff (e : ℝ) (f : ℤ → ℝ) :
    ∑ p ∈ J.edges, J.coeff e p * f p = ∑ j ∈ J.indices, J.weight e j * (f j + f (j + 1)) := by
  simp only [coeff, add_mul, mul_add, sum_add_distrib]
  congr 1
  · exact (sum_subset (fun _ hp => J.cut hp) fun p _ hp => by simp only [weight, if_neg hp, zero_mul]).symm
  · rw [J.sum_succ _ (by intro p hp; simp only [weight, if_neg hp, zero_mul])]
    simp only [add_sub_cancel_right]

end Layers
end ZilberPink.Coordinates.FixedPart
