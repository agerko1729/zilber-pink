import ZilberPink.Filtered

/-!
# Comparing the growth of two filtered images

Enlarging the smaller space by the kernel of the second projection
retains all of that kernel's contribution to the filtered rank.
If this enlargement gives no new directions in the first image
modulo the filtration, the first increment is at most the second.
-/

namespace ZilberPink.Filtered

variable {K E D T : Type*} [Field K] [AddCommGroup E] [Module K E]
  [FiniteDimensional K E] [AddCommGroup D] [Module K D]
  [AddCommGroup T] [Module K T] [FiniteDimensional K T]

/-- For a filtration-preserving map, the rank lost is the rank
of the preimage of the target filtration inside the domain. -/
theorem rank_sub_map_of_preserves {f : E →ₗ[K] D} {F A : Submodule K E}
    {G : Submodule K D} (h : A ⊓ F ≤ G.comap f) :
    rank F A - rank G (A.map f) = rank F (A ⊓ G.comap f) := by
  have hm : (A ⊓ G.comap f).map f = A.map f ⊓ G := by
    apply le_antisymm
    · rintro _ ⟨x, ⟨hx, hg⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, hg⟩
    · rintro _ ⟨⟨x, hx, rfl⟩, hg⟩
      exact ⟨x, ⟨hx, hg⟩, rfl⟩
  have hk : A ⊓ f.ker ≤ G.comap f := by
    rintro x ⟨_, hx⟩
    change f x ∈ G
    rw [show f x = 0 from hx]
    exact G.zero_mem
  have ha := map_add_kernel f A
  have hb := map_add_kernel f (A ⊓ G.comap f)
  rw [hm, inf_right_comm A, inf_eq_left.mpr hk] at hb
  unfold rank
  rw [inf_right_comm A, inf_eq_left.mpr h]
  omega

theorem increment_le_of_kernel {f : E →ₗ[K] D} {g : E →ₗ[K] T}
    {F A B : Submodule K E} {G : Submodule K D} {H : Submodule K T}
    (hle : A ≤ B) (hf : B ⊓ F ≤ G.comap f) (hg : Strict g F H B)
    (hk : rank G ((A ⊔ (B ⊓ g.ker)).map f) ≤ rank G (A.map f)) :
    rank G (B.map f) - rank G (A.map f) ≤ rank H (B.map g) - rank H (A.map g) := by
  let J := A ⊔ (B ⊓ g.ker)
  have hj : J ≤ B := sup_le hle inf_le_left
  have hgf : J ⊓ F ≤ H.comap g := by
    rintro x ⟨hx, hx'⟩
    exact (hg.le (show g x ∈ (B ⊓ F).map g from ⟨x, ⟨hj hx, hx'⟩, rfl⟩)).2
  have hl : rank F J - rank G (J.map f) ≤ rank F B - rank G (B.map f) := by
    rw [rank_sub_map_of_preserves ((inf_le_inf_right F hj).trans hf),
      rank_sub_map_of_preserves hf]
    exact rank_mono F (inf_le_inf_right _ hj)
  have hr : rank F B - rank H (B.map g) ≤ rank F J - rank H (J.map g) := by
    rw [hg.rank_sub_image, rank_sub_map_of_preserves hgf]
    apply rank_mono F
    refine le_inf le_sup_right ?_
    rintro x ⟨_, hx⟩
    change g x ∈ H
    rw [show g x = 0 from hx]
    exact H.zero_mem
  have ha : rank H (A.map g) ≤ rank H (J.map g) :=
    rank_mono H (Submodule.map_mono le_sup_left)
  change rank G (J.map f) ≤ rank G (A.map f) at hk
  omega

end ZilberPink.Filtered
