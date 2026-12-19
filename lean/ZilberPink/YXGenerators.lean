import ZilberPink.YXFinite
import ZilberPink.YXAccess
import ZilberPink.YXRotate

/-!
# Generators with six controlled segments on the punctured plane
-/

namespace ZilberPink.Energy.Cut

open Set Hermitian

variable {F Ω : Type*} [Group F] [TopologicalSpace Ω]
    (X : FlatCover F Ω) (P : Finset ℂ) (p : Ω) (R ε : ℝ)

structure Generators (S : Set F) : Prop where
  finite : S.Finite
  count : S.ncard ≤ 2 * P.card
  generates : Subgroup.closure S = ⊤
  access : ∀ a ∈ S, ∃ w, Access X P R ε p w ∧ Access X P R ε (X.deck a p) w

variable {X P p R ε}

theorem Bounds.generators [PreconnectedSpace Ω] {A : Axis} (h : Bounds P (X.z p) R ε A)
    (he : X.base = (P : Set ℂ)ᶜ) (hd : RightDeck X) :
    ∃ S, Generators X P p R ε S := by
  obtain ⟨S, hs, hs'⟩ := A.exists_sheet X he h.above h.regular.1
  obtain ⟨T, ht, ht'⟩ := A.exists_sheet X he h.below h.regular.2
  have hg := h.finite_labels hd hs ht
  refine ⟨S.transitions T, hg.1, hg.2, S.transitions_generate T hd ?_ ?_, ?_⟩
  · rw [he, hs, ht]
    exact A.safe_covers P h.injective
  · rw [hs, ht]
    exact ⟨X.z p, h.regular⟩
  intro a ha
  obtain ⟨b, hb, hgb, heq⟩ := A.transition_sample h.nonempty h.pos h.gaps hs ht ha
  have hlow (q : ℂ) (hq : q ∈ P) : ε ≤ |-R - A.y q| := by
    linarith only [h.gap_below q hq, neg_le_abs (-R - A.y q)]
  have hupp (q : ℂ) (hq : q ∈ P) : ε ≤ |R - A.y q| := (h.gap_above q hq).trans (le_abs_self _)
  have hi := A.access T ht h.below (by rw [abs_neg, abs_of_pos h.radius_pos]) hlow h.pos
    h.base h.apart (h.sample hb) hgb
  have hj := A.access (S.shift a) hs h.above (by rw [abs_of_pos h.radius_pos]) hupp h.pos
    h.base h.apart (h.sample hb) hgb
  rw [ht'] at hi
  change Access X P R ε (X.deck a (S.lift (X.z p))) (X.deck a (S.lift (A.point b 0))) at hj
  rw [hs', heq] at hj
  exact ⟨_, hi, hj⟩

theorem exists_generators [PreconnectedSpace Ω] (he : X.base = (P : Set ℂ)ᶜ) (hd : RightDeck X)
    (hn : P.Nonempty) {δ : ℝ} (hδ : 0 < δ)
    (hr : ∀ z ∈ insert (X.z p) P, ‖z‖ ≤ R)
    (hg : ∀ z ∈ insert (X.z p) P, ∀ w ∈ insert (X.z p) P, z ≠ w → δ ≤ dist z w) :
    ∃ S, Generators X P p (R + margin P.card δ) (margin P.card δ) S := by
  have hh : X.z p ∈ X.base := (X.proj p).property
  rw [he] at hh
  obtain ⟨A, hA⟩ := exists_bounds P (X.z p) hn hh hδ hr hg
  exact hA.generators he hd

end ZilberPink.Energy.Cut
