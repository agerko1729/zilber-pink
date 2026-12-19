import ZilberPink.Filtered

/-!
# Strict projections of equal filtered rank reflect the filtration
-/

namespace ZilberPink.Filtered

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] {F J : Submodule K V} {G : Submodule K W} {L : V →ₗ[K] W}

theorem Strict.reflect_of_rank_le (hs : Strict L F G J)
    (hr : rank F J ≤ rank G (J.map L)) {x : V} (hx : x ∈ J) (hl : L x ∈ G) : x ∈ F := by
  have he := hs.rank_sub_image
  have hz : rank F (J ⊓ L.ker) ≤ 0 := by omega
  have hk : J ⊓ L.ker ≤ F := by
    apply inf_eq_left.mp
    apply Submodule.eq_of_le_of_finrank_le inf_le_left
    unfold rank at hz
    omega
  have hm : L x ∈ (J ⊓ F).map L := by
    rw [show (J ⊓ F).map L = _ from hs]
    exact ⟨⟨x,hx,rfl⟩,hl⟩
  obtain ⟨y,⟨hy,hf⟩,heq⟩ := hm
  have hd : x-y ∈ F := hk ⟨J.sub_mem hx hy,by simp [heq]⟩
  simpa only [sub_add_cancel] using F.add_mem hd hf

end ZilberPink.Filtered
