import ZilberPink.BKUCrossTwo

/-!
# One pair exempt from the finiteness test for losses of one

A detecting pair has dominant joint image on the input.
If at most one unordered pair can give infinitely many
correspondences of strict loss, all relative optima retaining
the individual images can be cut out using only finitely
many preimages. This uses the loss of at least two at
every strict enlargement of a source optimum.
-/

namespace ZilberPink.Coordinates.LineProduct

open Set WeightedVariation PairLoss AffineLine
noncomputable section
variable {B : ModelObj} {w : ℤ} (L : List (Axis B w)) (Y : Subvariety B.X) (a b : Axis B w)

def ExceptPair : Prop :=
  ∀ c ∈ L, ∀ d ∈ L, c ≠ d → (c.pair_regular d).imageClosure Y = whole _ →
    (c.curves d).Finite ∨ (d.curves c).Finite ∨ (c = a ∧ d = b) ∨ (c = b ∧ d = a)

def Axis.doubleCuts : Set (Set B.X) :=
  (fun U : Subvariety ((model a.P).Product (model b.P)) => a.pair b ⁻¹' (U : Set _)) '' a.curvesTwo b

theorem Axis.doubleCuts_closed {D : Set B.X} (h : D ∈ a.doubleCuts b) : IsClosed D := by
  obtain ⟨C, _, rfl⟩ := h
  exact C.isClosed.preimage (a.pair_regular b).continuous

variable {L Y a b} {Z T : Subvariety B.X}

theorem ExceptPair.separate (hf : ExceptPair L Y a b) (hz : Z ≤ T) (ht : T ≤ Y)
    (hr : Retains L Z Y) (hd : 2 ≤ loss (B := B) (sum (systems L)) Z T) :
    ∃ D ∈ cuts L ∪ a.doubleCuts b, (Z : Set B.X) ⊆ D ∧ ¬ (T : Set B.X) ⊆ D := by
  by_contra! hn
  have he (c : Axis B w) (hc : c ∈ L) (d : Axis B w) (hh : d ∈ L)
      (hs : (d.pull.plus c.pull).V.data.a Z < (d.pull.plus c.pull).V.data.a T) :
      c ≠ d ∧ ((c = a ∧ d = b) ∨ (c = b ∧ d = a)) := by
    have hu := hs.trans_le ((d.pull.plus c.pull).V.domain_mono ht)
    have hne := (Axis.depends_of_drop (hz.trans ht) (hr c hc) (hr d hh) hu).1
    have hy := (c.drop_images d (hz.trans ht) (hr c hc) (hr d hh) hu).1
    rcases hf c hc d hh hne hy with hf' | hf' | hf'
    · obtain ⟨D, hD, hZ, hT⟩ := c.separate d hf' hz ht (hr c hc) (hr d hh) hs
      exact (hT (hn D (.inl (mem_iUnion₂.mpr ⟨c, hc, mem_iUnion₂.mpr ⟨d, hh, hD⟩⟩)) hZ)).elim
    · rw [c.pair_rank_swap d Z, c.pair_rank_swap d T] at hs
      obtain ⟨D, hD, hZ, hT⟩ := d.separate c hf' hz ht (hr d hh) (hr c hc) hs
      exact (hT (hn D (.inl (mem_iUnion₂.mpr ⟨d, hh, mem_iUnion₂.mpr ⟨c, hc, hD⟩⟩)) hZ)).elim
    exact ⟨hne, hf'⟩
  have hdel (J : List (Axis B w)) (hj : ∀ c ∈ J, c ∈ L)
      (ho : a ∉ J ∨ b ∉ J) : loss (B := B) (sum (systems J)) Z T = 0 := by
    unfold loss
    apply sub_eq_zero.mpr
    symm
    apply (PairDrop.eq_iff (B := B) (systems J) hz).mpr
    intro U hu V hv
    obtain ⟨d, hh, rfl⟩ := List.mem_map.mp hu
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hv
    apply le_antisymm ((d.pull.plus c.pull).V.domain_mono hz)
    by_contra! hs
    rcases (he c (hj _ hc) d (hj _ hh) hs).2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ho.elim (fun h => h hc) (fun h => h hh)
    · exact ho.elim (fun h => h hh) (fun h => h hc)
  have hab : a ∈ L ∧ b ∈ L ∧ a ≠ b := by
    have hu : (sum (systems L)).V.data.a Z < (sum (systems L)).V.data.a T := by
      unfold loss at hd
      omega
    obtain ⟨U, hU, V, hV, hs⟩ := (PairDrop.lt_iff (B := B) (systems L) hz).mp hu
    obtain ⟨d, hh, rfl⟩ := List.mem_map.mp hU
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hV
    rcases he c hc d hh hs with ⟨hne, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨hc, hh, hne⟩
    · exact ⟨hh, hc, hne.symm⟩
  obtain ⟨ha, hb, hne⟩ := hab
  rw [loss_eq_of_deletion hz ha hb hne
    (fun J h => hdel J (fun c hc => (h c hc).1) (.inl (fun hh => (h a hh).2 rfl)))
    (fun J h => hdel J (fun c hc => (h c hc).1) (.inr (fun hh => (h b hh).2 rfl)))] at hd
  unfold loss at hd
  have hu := (b.pull.plus a.pull).V.domain_mono ht
  obtain ⟨hy, hc, _⟩ := a.drop_images b (hz.trans ht) (hr a ha) (hr b hb) (by omega)
  let C := (a.pair_regular b).imageClosure Z
  have hC : C ∈ a.curvesTwo b := by
    refine ⟨hc.1, hc.2.1, ?_⟩
    rw [← hy, ← a.pair_rank, ← a.pair_rank]
    omega
  have hh := hn _ (.inr ⟨C, hC, rfl⟩) (fun x hx =>
    show a.pair b x ∈ closure (a.pair b '' (Z : Set B.X)) from subset_closure ⟨x, hx, rfl⟩)
  have hl : (a.pair_regular b).imageClosure T ≤ C := closure_minimal (image_subset_iff.mpr hh) C.isClosed
  have hi := (a.external b).domain_mono hl
  rw [← a.pair_rank, ← a.pair_rank] at hi
  omega

end
end ZilberPink.Coordinates.LineProduct
