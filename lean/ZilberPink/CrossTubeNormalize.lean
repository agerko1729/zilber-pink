import ZilberPink.CrossTubeAffine

/-!
# Normalizing two punctures to zero and one
-/

namespace ZilberPink.Coordinates.AffineLine

open Set
noncomputable section

variable {u v : ℂ} {P : Finset ℂ}

def normalized (u v : ℂ) (P : Finset ℂ) : Finset ℂ :=
  P.image fun z => (z-u)/(v-u)

theorem fullMatches_iff_normalized (P : Finset ℂ) (h : u ≠ v) :
    FullMatches P ↔ FullMatches (normalized u v P) := by
  have hn : v-u ≠ 0 := sub_ne_zero.mpr h.symm
  apply fullMatches_iff_of_affine (b:=u) hn
  intro z
  constructor
  · intro hz
    exact Finset.mem_image.mpr ⟨_,hz,by simp [hn]⟩
  intro hz
  obtain ⟨w,hw,he⟩ := Finset.mem_image.mp hz
  have he' : (v-u)*z+u = w := by rw [← he]; field_simp; ring
  rwa [he']

theorem fullMatches_of_normalized_algebraic (h : u ≠ v) (hP : ∀ t ∈ P, IsAlgebraic ℚ ((t-u)/(v-u))) :
    FullMatches P := by
  refine (fullMatches_iff_normalized P h).mpr (fullMatches_of_algebraic fun z hz => ?_)
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
  exact hP x hx

theorem fullMatches_of_card_le_two (hP : P.card ≤ 2) : FullMatches P := by
  rcases (show P.card = 0 ∨ P.card = 1 ∨ P.card = 2 by omega) with h | h | h
  · rw [Finset.card_eq_zero.mp h]
    exact fullMatches_of_algebraic (by simp)
  · obtain ⟨u,rfl⟩ := Finset.card_eq_one.mp h
    exact fullMatches_of_normalized_algebraic (u:=u) (v:=u+1) (by simp) (by simp [isAlgebraic_zero])
  obtain ⟨u,v,huv,rfl⟩ := Finset.card_eq_two.mp h
  exact fullMatches_of_normalized_algebraic huv (by simp [sub_ne_zero.mpr huv.symm,isAlgebraic_zero,isAlgebraic_one])

end
end ZilberPink.Coordinates.AffineLine
