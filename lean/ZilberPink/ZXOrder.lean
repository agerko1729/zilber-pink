import ZilberPink.NFEdges

/-!
# Compressing the Hodge indices

The number of indices above a layer minus the number
below it is odd under reflection. It drops by two
between consecutive integers when both occur. Its
magnitude is bounded in terms of the rank alone.
-/

namespace ZilberPink.Coordinates.FixedPart

open Finset

variable {r : ℕ}

theorem exists_small_layers (w : ℤ) (a : Fin r → ℤ) :
    ∃ J : Layers w a, J.indices.card ≤ 6 * r := by
  let L := fun i => ({a i, a i - 1, a i + 1} : Finset ℤ)
  let U := univ.biUnion L
  let K := U ∪ U.image (fun p => w - p)
  have h (i : Fin r) {p : ℤ} (hp : p ∈ L i) : p ∈ K :=
    mem_union_left _ (mem_biUnion.mpr ⟨i,mem_univ i,hp⟩)
  have he (p : ℤ) (hp : p ∈ K) : w - p ∈ K := by
    rcases mem_union.mp hp with hp | hp
    · exact mem_union_right _ (mem_image_of_mem _ hp)
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    rw [sub_sub_cancel]
    exact mem_union_left _ hq
  let J : Layers w a := ⟨K,he,fun i => h i (by simp [L]),fun i => h i (by simp [L]),fun i => h i (by simp [L])⟩
  have hL (i : Fin r) : (L i).card ≤ 3 := by
    unfold L
    exact (card_insert_le ..).trans (by have hh := card_insert_le (a i-1) {a i+1}; simp only [card_singleton] at hh; omega)
  have hu : U.card ≤ 3 * r := calc
    U.card ≤ ∑ i, (L i).card := card_biUnion_le
    _ ≤ ∑ _ : Fin r, 3 := sum_le_sum fun i _ => hL i
    _ = 3 * r := by simp [mul_comm]
  refine ⟨J,?_⟩
  have hi : (U.image (fun p => w - p)).card ≤ U.card := card_image_le
  exact (card_union_le ..).trans (by omega)

namespace Layers

variable {w : ℤ} {a : Fin r → ℤ} (J : Layers w a)

private def sign (p q : ℤ) : ℝ := if p < q then 1 else if q < p then -1 else 0

def score (p : ℤ) : ℝ := ∑ q ∈ J.indices, sign p q

theorem score_bound (p : ℤ) : |J.score p| ≤ J.indices.card := by
  calc
    |J.score p| ≤ ∑ q ∈ J.indices, |sign p q| := abs_sum_le_sum_abs ..
    _ ≤ ∑ _ ∈ J.indices, (1 : ℝ) := sum_le_sum fun q _ => by unfold sign; split_ifs <;> norm_num
    _ = _ := by simp

theorem score_flip (p : ℤ) : J.score (w - p) = -J.score p := by
  unfold score
  rw [← sum_flip J.symm (sign (w - p)),← sum_neg_distrib]
  refine sum_congr rfl fun q _ => ?_
  unfold sign
  split_ifs <;> first | omega | norm_num

theorem score_succ {p : ℤ} (hp : p ∈ J.indices) (hq : p + 1 ∈ J.indices) :
    J.score (p + 1) = J.score p - 2 := by
  have h (q : ℤ) : sign (p + 1) q = sign p q - (if q = p then 1 else 0) -
      (if q = p + 1 then 1 else 0) := by
    unfold sign
    split_ifs <;> first | omega | norm_num
  simp only [score,h,sum_sub_distrib,sum_ite_eq',hp,hq,if_true]
  ring

end Layers
end ZilberPink.Coordinates.FixedPart
