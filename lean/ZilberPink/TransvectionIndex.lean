import ZilberPink.ScottIndex

/-!
# Positive index for a rank-two system with at most three nonscalar local operators
-/

namespace ZilberPink

namespace Scott

open Module
variable {K : Type} [Field K] {r : ℕ}

theorem codim_scalar (k : K) : codim (k • (1 : Mat K r)) = 0 := by
  have h : commutator (k • (1 : Mat K r)) (k • 1) = 0 := by
    apply LinearMap.ext
    intro X
    change (k • 1) * X - X * (k • 1) = 0
    rw [smul_mul_assoc,mul_smul_comm,one_mul,mul_one,sub_self]
  rw [codim,h,LinearMap.range_zero,finrank_bot]

@[simp] theorem codim_one : codim (1 : Mat K r) = 0 := by
  simpa only [one_smul] using codim_scalar (r := r) (1 : K)

theorem codim_two_le (A : Mat K 2) : codim A ≤ 2 := by
  by_cases ha : ∃ c : K, c • (1 : Mat K 2) = A
  · obtain ⟨c,rfl⟩ := ha
    rw [codim_scalar]
    exact Nat.zero_le _
  let L := commutator A A
  let w : Fin 2 → L.ker := ![⟨A,mem_kernel.mpr rfl⟩,⟨1,mem_kernel.mpr (by simp)⟩]
  have hi : LinearIndependent K w := by
    apply linearIndependent_fin2.mpr
    exact ⟨fun h => one_ne_zero (congrArg Subtype.val h : (1 : Mat K 2) = 0),
      fun c h => ha ⟨c,congrArg Subtype.val h⟩⟩
  have hs : 2 ≤ finrank K L.ker := by simpa using hi.fintype_card_le_finrank
  have hd : finrank K (Mat K 2) = 4 := by simp [Mat,finrank_matrix]
  have he := L.finrank_range_add_finrank_ker
  change finrank K L.range ≤ 2
  omega

end Scott

namespace Coordinates.AffineLine

open RiemannCover.Inertia
variable {P : Finset ℂ} {x : Space P} (V : Variation (model P) 2)

theorem rigidityIndex_of_three (S : Finset Place) (hs : S.card ≤ 3)
    (h : ∀ b ∈ puncturePlaces P, b ∉ S → localCodimension V x b = 0) :
    2 ≤ rigidityIndex V x := by
  classical
  let U := puncturePlaces P ∩ S
  have he : ∑ b ∈ U, localCodimension V x b = ∑ b ∈ puncturePlaces P, localCodimension V x b := by
    refine Finset.sum_subset Finset.inter_subset_left fun b hb hn => h b hb ?_
    exact fun ht => hn (Finset.mem_inter.mpr ⟨hb,ht⟩)
  have hd : U.card ≤ 3 := (Finset.card_le_card Finset.inter_subset_right).trans hs
  have hu : (∑ b ∈ U, localCodimension V x b) ≤ U.card * 2 := calc
    _ ≤ ∑ _ ∈ U, 2 := Finset.sum_le_sum fun b _ => Scott.codim_two_le _
    _ = _ := by simp
  rw [rigidityIndex,← he]
  omega

end Coordinates.AffineLine
end ZilberPink
