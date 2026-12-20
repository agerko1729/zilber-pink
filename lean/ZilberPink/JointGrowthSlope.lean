import ZilberPink.JointGrowthSamples
import Mathlib.Data.Int.ConditionallyCompleteOrder

/-!
# The smallest possible maximal increase in joint orbit rank
-/

namespace ZilberPink.Coordinates.JointGrowth

open Set
noncomputable section
variable {B : ModelObj} {w : ℤ} (W : WeightedVariation B.M w) (S : Set B.X)

/-- Largest rank increase from a point in `S` after the listed samples. -/
def width (L : List B.X) : ℤ := sSup (gain W L '' S)

/-- An integer that will be the eventual increase per added sample. -/
def slope : ℤ := sInf (range (width W S))

theorem bounded_gain (L : List B.X) : BddAbove (gain W L '' S) := by
  refine ⟨W.V.data.a (whole B.X),?_⟩
  rintro _ ⟨x,_,rfl⟩
  exact (gain_le W L x).trans ((W.V.domain_isGreatest _).2 ⟨x,mem_univ _,rfl⟩)

theorem gain_le_width (L : List B.X) {x : B.X} (hx : x ∈ S) : gain W L x ≤ width W S L :=
  le_csSup (bounded_gain W S L) ⟨x,hx,rfl⟩

theorem width_attained (hs : S.Nonempty) (L : List B.X) : ∃ x ∈ S, gain W L x = width W S L :=
  Int.csSup_mem (hs.image _) (bounded_gain W S L)

theorem width_nonneg (hs : S.Nonempty) (L : List B.X) : 0 ≤ width W S L := by
  obtain ⟨x,hx⟩ := hs
  exact (gain_nonneg W L x).trans (gain_le_width W S L hx)

private theorem bounded_width (hs : S.Nonempty) : BddBelow (range (width W S)) :=
  ⟨0,by rintro _ ⟨L,rfl⟩;exact width_nonneg W S hs L⟩

theorem slope_le_width (hs : S.Nonempty) (L : List B.X) : slope W S ≤ width W S L :=
  csInf_le (bounded_width W S hs) (mem_range_self L)

theorem slope_attained (hs : S.Nonempty) : ∃ L, width W S L = slope W S :=
  Int.csInf_mem (range_nonempty _) (bounded_width W S hs)

theorem slope_nonneg (hs : S.Nonempty) : 0 ≤ slope W S := by
  obtain ⟨L,hL⟩ := slope_attained W S hs
  exact (width_nonneg W S hs L).trans_eq hL

theorem slope_mono (hs : S.Nonempty) {T : Set B.X} (hst : S ⊆ T) : slope W S ≤ slope W T := by
  obtain ⟨L,hL⟩ := slope_attained W T (hs.mono hst)
  obtain ⟨x,hx,hg⟩ := width_attained W S hs L
  exact (slope_le_width W S hs L).trans (hg.symm.le.trans ((gain_le_width W T L (hst hx)).trans_eq hL))

theorem size_append_le (K L : List B.X) (hK : ∀ x ∈ K, x ∈ S) :
    size W (K ++ L) ≤ (K.length:ℤ) * width W S L + size W L := by
  induction K with
  | nil => simp
  | cons x K ih =>
    have ht := ih (fun y hy => hK y (List.mem_cons_of_mem _ hy))
    have hu := (gain_anti W (add_list W K L) x).trans (gain_le_width W S L (hK x List.mem_cons_self))
    unfold gain at hu
    simp only [List.cons_append,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    omega

theorem size_le (hs : S.Nonempty) : ∃ c : ℤ, ∀ K : List B.X, (∀ x ∈ K, x ∈ S) →
    size W K ≤ (K.length:ℤ) * slope W S + c := by
  obtain ⟨L,hL⟩ := slope_attained W S hs
  refine ⟨size W L,fun K hK => ?_⟩
  rw [← hL]
  exact (size_le_append W K L).trans (size_append_le W S K L hK)

end
end ZilberPink.Coordinates.JointGrowth
