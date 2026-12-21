import ZilberPink.BKUCrossDimension
import ZilberPink.PairLossGeneric

/-!
# A retaining divisor loses orbit dimension on a single pair

Deleting either coordinate of a dropping pair leaves a
family whose joint fibers have the same dimension bound.
A further drop in that family would allow a second deletion.
Subadditivity then concentrates the entire loss on the pair.
-/

namespace ZilberPink.Coordinates.LineProduct

open AffineLine Set WeightedVariation PairLoss
noncomputable section
open Classical
variable {B : ModelObj} {w : ℤ} {Z Y : Subvariety B.X} {k : ℤ}
    {L : List (Axis B w)} {a b : Axis B w}

theorem Axis.depends_of_drop (hle : Z ≤ Y) (ha : a.regular.imageClosure Z = a.regular.imageClosure Y)
    (hb : b.regular.imageClosure Z = b.regular.imageClosure Y)
    (hd : (b.pull.plus a.pull).V.data.a Z < (b.pull.plus a.pull).V.data.a Y) :
    a ≠ b ∧ a.Depends b Z := by
  obtain ⟨_, hc, hr⟩ := a.drop_images b hle ha hb hd
  refine ⟨?_, a.depends_of_curve b hr ((b.varies_iff Z).mpr ((a.snd_image b Z).symm.trans hc.2.1))⟩
  intro he
  subst b
  let U := a.pull
  have hv : U.V.data.a Z = U.V.data.a Y :=
    (a.system.V.pullback_ranks a.regular (smooth a.P) Z).2.trans
      ((congrArg a.system.V.data.a ha).trans (a.system.V.pullback_ranks a.regular (smooth a.P) Y).2.symm)
  have hn : U.V.LocalHodgeRepresentation (U.plus U).V := representation_pair (.refl _) (.refl _)
  have hm := hn.increment B.smooth hle
  change (U.plus U).V.data.a Z < (U.plus U).V.data.a Y at hd
  omega

variable (hle : Z ≤ Y) (hr : Retains L Z Y) (hf : FiberBound L.toFinset Z k)
    (hc : k + L.toFinset.card ≤ sdim Z + 1)

include hle hr hf hc in
theorem zero_without_axis (ha : a ∈ L) (hb : b ∈ L) (hne : a ≠ b) (hd : a.Depends b Z)
    (J : List (Axis B w)) (hj : ∀ c ∈ J, c ∈ L ∧ c ≠ a) :
    loss (B := B) (sum (systems J)) Z Y = 0 := by
  have hg := hf.erase (List.mem_toFinset.mpr hb) hne hd
  let S := L.toFinset.erase a
  have hs : k + S.card ≤ sdim Z := by
    have hu := Finset.card_erase_add_one (List.mem_toFinset.mpr ha)
    change S.card + 1 = _ at hu
    omega
  have hi (c : Axis B w) (hh : c ∈ J) : c ∈ S :=
    Finset.mem_erase.mpr ⟨(hj c hh).2, List.mem_toFinset.mpr (hj c hh).1⟩
  unfold loss
  apply sub_eq_zero.mpr
  symm
  apply (PairDrop.eq_iff (B := B) (systems J) hle).mpr
  intro U hU V hV
  obtain ⟨d, hd', rfl⟩ := List.mem_map.mp hU
  obtain ⟨c, hc', rfl⟩ := List.mem_map.mp hV
  apply le_antisymm ((d.pull.plus c.pull).V.domain_mono hle)
  by_contra! hl
  obtain ⟨hcd, hdep⟩ := Axis.depends_of_drop hle (hr c (hj c hc').1) (hr d (hj d hd').1) hl
  have he := (hg.erase (hi d hd') hcd hdep).dimension
  change sdim Z ≤ k + (S.erase c).card at he
  have hu := Finset.card_erase_add_one (hi c hc')
  omega

include hle in
theorem loss_eq_of_deletion (ha : a ∈ L) (hb : b ∈ L) (hne : a ≠ b)
    (h₁ : ∀ J : List (Axis B w), (∀ c ∈ J, c ∈ L ∧ c ≠ a) → loss (B := B) (sum (systems J)) Z Y = 0)
    (h₂ : ∀ J : List (Axis B w), (∀ c ∈ J, c ∈ L ∧ c ≠ b) → loss (B := B) (sum (systems J)) Z Y = 0) :
    loss (B := B) (sum (systems L)) Z Y = loss (B := B) (b.pull.plus a.pull) Z Y := by
  let U := b.pull
  let V := a.pull
  let J := ((L.toFinset.erase a).erase b).toList
  let T := sum (systems J)
  have hJ (c : Axis B w) : c ∈ J ↔ c ∈ L ∧ c ≠ a ∧ c ≠ b := by
    simp only [J, Finset.mem_toList, Finset.mem_erase, List.mem_toFinset]
    tauto
  have hU : loss (B := B) (U.plus T) Z Y = 0 := by
    apply h₁ (b :: J)
    intro c h
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨hb, hne.symm⟩
    exact ⟨((hJ c).mp h).1, ((hJ c).mp h).2.1⟩
  have hV : loss (B := B) (V.plus T) Z Y = 0 := by
    apply h₂ (a :: J)
    intro c h
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨ha, hne⟩
    exact ⟨((hJ c).mp h).1, ((hJ c).mp h).2.2⟩
  have hj : (U.plus (V.plus T)).V.LocalHodgeRepresentation (sum (systems L)).V := by
    apply representation_sum
    intro W hW
    obtain ⟨c, hc', rfl⟩ := List.mem_map.mp hW
    by_cases he : c = b
    · subst c
      exact MovingField.left U (V.plus T)
    apply (MovingField.right U (V.plus T)).trans
    by_cases he' : c = a
    · subst c
      exact MovingField.left V T
    exact (MovingField.right V T).trans
      (quotient_of_mem (L := systems J) (List.mem_map.mpr ⟨c, (hJ c).mpr ⟨hc', he', he⟩, rfl⟩)).representation
  refine le_antisymm ((loss_le _ _ hle hj).trans ?_)
    (loss_le _ _ hle (PairDrop.pair_representation (B := B) (systems L)
      (List.mem_map.mpr ⟨b, hb, rfl⟩) (List.mem_map.mpr ⟨a, ha, rfl⟩)))
  have hs := subadditive (B := B) U V T hle
  have hv : 0 ≤ loss (B := B) V Z Y := sub_nonneg.mpr (V.V.domain_mono hle)
  have ht : 0 ≤ loss (B := B) T Z Y := sub_nonneg.mpr (T.V.domain_mono hle)
  change loss (B := B) (U.plus (V.plus T)) Z Y ≤ loss (B := B) (U.plus V) Z Y
  omega

include hle hr hf hc in
theorem loss_eq_pair (ha : a ∈ L) (hb : b ∈ L)
    (hd : (b.pull.plus a.pull).V.data.a Z < (b.pull.plus a.pull).V.data.a Y) :
    loss (B := B) (sum (systems L)) Z Y = loss (B := B) (b.pull.plus a.pull) Z Y := by
  obtain ⟨hne, h₁⟩ := Axis.depends_of_drop hle (hr a ha) (hr b hb) hd
  have hd' := hd
  rw [a.pair_rank_swap b Z, a.pair_rank_swap b Y] at hd'
  have h₂ := (Axis.depends_of_drop hle (hr b hb) (hr a ha) hd').2
  exact loss_eq_of_deletion hle ha hb hne (zero_without_axis hle hr hf hc ha hb hne h₁)
    (zero_without_axis hle hr hf hc hb ha hne.symm h₂)

end
end ZilberPink.Coordinates.LineProduct
