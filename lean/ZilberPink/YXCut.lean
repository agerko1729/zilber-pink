import ZilberPink.YXPlane

/-!
# Covering the punctured plane by two open cut planes
-/

namespace ZilberPink.Energy.Cut.Axis

open Set

variable (A : Axis) (P : Finset ℂ)

def safe (s : ℝ) : Set ℂ :=
  {z | ∀ p ∈ P, A.x z ≠ A.x p ∨ s * A.y p < s * A.y z}

theorem open_safe (s : ℝ) : IsOpen (A.safe P s) := by
  have he : A.safe P s = ⋂ p ∈ P, ({z | A.x z ≠ A.x p} ∪ {z | s * A.y p < s * A.y z}) := by
    ext z
    simp only [safe, mem_setOf_eq, mem_iInter, mem_union]
  rw [he]
  exact isOpen_biInter_finset fun p _ => (isOpen_ne_fun A.continuous_x continuous_const).union
    (isOpen_lt continuous_const (continuous_const.mul A.continuous_y))

theorem safe_avoids (s : ℝ) : A.safe P s ⊆ (P : Set ℂ)ᶜ := by
  intro z hz hp
  exact (hz z hp).elim (fun h => h rfl) (lt_irrefl _)

theorem safe_covers (hi : InjOn A.x (P : Set ℂ)) :
    (P : Set ℂ)ᶜ ⊆ A.safe P 1 ∪ A.safe P (-1) := by
  intro z hz
  by_cases h : ∃ p ∈ P, A.x z = A.x p
  · obtain ⟨p, hp, he⟩ := h
    have hy : A.y z ≠ A.y p := by
      intro hh
      have eq : z = p := by rw [← A.point_xy z, he, hh, A.point_xy]
      exact hz (eq.symm ▸ hp)
    have H (s : ℝ) (hs : s * A.y p < s * A.y z) : z ∈ A.safe P s := by
      intro q hq
      by_cases hk : A.x z = A.x q
      · exact .inr (by rwa [hi hq hp (hk.symm.trans he)])
      exact .inl hk
    rcases lt_or_gt_of_ne hy with h | h
    · exact .inr (H _ (by simpa using h))
    · exact .inl (H _ (by simpa using h))
  exact .inl fun p hp => .inl fun he => h ⟨p, hp, he⟩

theorem regular_iff (z : ℂ) :
    z ∈ A.safe P 1 ∩ A.safe P (-1) ↔ ∀ p ∈ P, A.x z ≠ A.x p := by
  refine ⟨fun h p hp he => ?_, fun h => ⟨fun p hp => .inl (h p hp), fun p hp => .inl (h p hp)⟩⟩
  have h₁ := (h.1 p hp).resolve_left (not_not_intro he)
  have h₂ := (h.2 p hp).resolve_left (not_not_intro he)
  linarith only [h₁, h₂]

end ZilberPink.Energy.Cut.Axis
