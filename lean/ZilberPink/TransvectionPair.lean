import ZilberPink.TransvectionBranch
import ZilberPink.TransvectionRanks

/-!
# Distinct finite pole sets force independent elliptic monodromy
-/

namespace ZilberPink.Legendre.Parameter

open Set Coordinates AffineLine
noncomputable section
variable {P : Finset ℂ} {A B : Parameter (model P)} {a b c d : ℂ}

def branches (a b : ℂ) : Finset ℂ := {-b/a,(1-b)/a}

theorem card_branches (ha : a ≠ 0) (b : ℂ) : (branches a b).card = 2 := by
  apply Finset.card_pair
  intro he
  have ht := (div_left_inj' ha).mp he
  have hz : (1:ℂ) = 0 := by linear_combination -ht
  exact one_ne_zero hz

theorem mem_branches (ha : a ≠ 0) (b p : ℂ) :
    p ∈ branches a b ↔ a*p+b = 0 ∨ a*p+b = 1 := by
  simp only [branches,Finset.mem_insert,Finset.mem_singleton,eq_div_iff ha]
  constructor
  · rintro (h | h)
    · left; linear_combination h
    · right; linear_combination h
  rintro (h | h)
  · left; linear_combination h
  · right; linear_combination h

theorem loop_of_distinct_branches (ha : a ≠ 0) (hA : ∀ x, A.f x = a * coord x + b)
    (hc : c ≠ 0) (hB : ∀ x, B.f x = c * coord x + d)
    (hne : branches a b ≠ branches c d) (z : Space P) :
    A.variation.HasUnipotentLoop B.variation z := by
  have hs : ¬ branches a b ⊆ branches c d := fun h =>
    hne (Finset.eq_of_subset_of_card_le h (by rw [card_branches ha,card_branches hc]))
  obtain ⟨p,hp,hn⟩ := Finset.not_subset.mp hs
  rw [mem_branches ha] at hp
  rw [mem_branches hc,not_or] at hn
  obtain ⟨i,hi⟩ := patch_of_affine hc hB hn.1 hn.2
  exact loop_of_branch ha hA hp hi z

theorem ranks_of_distinct_branches (ha : a ≠ 0) (hA : ∀ x, A.f x = a * coord x + b)
    (hc : c ≠ 0) (hB : ∀ x, B.f x = c * coord x + d)
    (hne : branches a b ≠ branches c d) (z : Space P) :
    let V := A.variation.directSum B.variation rfl
    V.monodromyDimension z = 6 ∧ V.data.p (whole (Space P)) = 1 ∧ V.data.a (whole (Space P)) = 2 :=
  A.variation.independent_unipotent_ranks B.variation rfl (smooth P) (sdim_whole P).le
    (loop_of_distinct_branches ha hA hc hB hne z) (loop_of_distinct_branches hc hB ha hA hne.symm z) z

end
end ZilberPink.Legendre.Parameter
