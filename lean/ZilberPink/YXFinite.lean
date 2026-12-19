import ZilberPink.YXConnected
import ZilberPink.YXBounds
import Mathlib.Data.Set.Card

/-!
# Counting the transition matrices of a cover
-/

namespace ZilberPink.Energy.Cut.Bounds

open Set Hermitian

variable {F Ω : Type*} [Group F] [TopologicalSpace Ω] {X : FlatCover F Ω}
    {A : Axis} {P : Finset ℂ} {z : ℂ} {R ε : ℝ} {S T : Sheet X}

theorem finite_labels (h : Bounds P z R ε A) (hd : RightDeck X)
    (hs : S.region = A.safe P 1) (ht : T.region = A.safe P (-1)) :
    (S.transitions T).Finite ∧ (S.transitions T).ncard ≤ 2 * P.card := by
  classical
  have he (a : F) (ha : a ∈ S.transitions T) := A.transition_sample h.nonempty h.pos h.gaps hs ht ha
  let f := fun a => if ha : a ∈ S.transitions T then (he a ha).choose else 0
  have hm : MapsTo f (S.transitions T) (A.samples P ε) := by
    intro a ha
    rw [show f a = (he a ha).choose from dif_pos ha]
    exact (he a ha).choose_spec.1
  have hi : InjOn f (S.transitions T) := by
    intro a ha b hb hab
    have hh (c : F) (hc : c ∈ S.transitions T) :
        X.deck c (S.lift (A.point (f c) 0)) = T.lift (A.point (f c) 0) := by
      rw [show f c = (he c hc).choose from dif_pos hc]
      exact (he c hc).choose_spec.2.2
    have hk := hh a ha
    rw [hab] at hk
    exact hd.free _ (hk.trans (hh b hb).symm)
  have hf := (A.samples P ε).finite_toSet
  refine ⟨Set.Finite.of_injOn hm hi hf, (ncard_le_ncard_of_injOn f hm hi hf).trans ?_⟩
  rw [ncard_coe_finset, Axis.samples, two_mul]
  exact (Finset.card_union_le _ _).trans (add_le_add Finset.card_image_le Finset.card_image_le)

end ZilberPink.Energy.Cut.Bounds
