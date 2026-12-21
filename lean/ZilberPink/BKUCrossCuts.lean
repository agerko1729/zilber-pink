import ZilberPink.BKUCrossProjection

/-!
# A finite set of pair preimages detects retained orbit growth
-/

namespace ZilberPink.Coordinates.LineProduct

open AffineLine Set WeightedVariation
noncomputable section
variable {B : ModelObj} {w : ℤ} {Z T Y : Subvariety B.X} (a b : Axis B w)

def Axis.cuts : Set (Set B.X) :=
  {D | (a.curves b).Finite ∧ ∃ C ∈ a.curves b, D = a.pair b ⁻¹' (C : Set ((model a.P).Product (model b.P)))}

theorem Axis.cuts_finite : (a.cuts b).Finite := by
  by_cases h : (a.curves b).Finite
  · apply (h.image (fun U : Subvariety ((model a.P).Product (model b.P)) =>
      a.pair b ⁻¹' (U : Set ((model a.P).Product (model b.P))))).subset
    rintro _ ⟨_, C, hc, rfl⟩
    exact ⟨C, hc, rfl⟩
  exact finite_empty.subset (fun _ ht => (h ht.1).elim)

theorem Axis.separate (hf : (a.curves b).Finite) (hz : Z ≤ T) (ht : T ≤ Y)
    (ha : a.regular.imageClosure Z = a.regular.imageClosure Y)
    (hb : b.regular.imageClosure Z = b.regular.imageClosure Y)
    (hd : (b.pull.plus a.pull).V.data.a Z < (b.pull.plus a.pull).V.data.a T) :
    ∃ D ∈ a.cuts b, (Z : Set B.X) ⊆ D ∧ ¬ (T : Set B.X) ⊆ D := by
  let C := (a.pair_regular b).imageClosure Z
  have hc : C ∈ a.curves b :=
    (a.drop_images b (hz.trans ht) ha hb (hd.trans_le ((b.pull.plus a.pull).V.domain_mono ht))).2.1
  refine ⟨a.pair b ⁻¹' (C : Set ((model a.P).Product (model b.P))), ⟨hf, C, hc, rfl⟩, fun x hx =>
    show a.pair b x ∈ closure (a.pair b '' (Z : Set B.X)) from subset_closure ⟨x, hx, rfl⟩, fun he => ?_⟩
  have hl : (a.pair_regular b).imageClosure T ≤ C := closure_minimal (image_subset_iff.mpr he) C.isClosed
  rw [a.pair_rank, a.pair_rank] at hd
  exact hd.not_ge ((a.external b).domain_mono hl)

variable (L : List (Axis B w))

def cuts : Set (Set B.X) := ⋃ a ∈ {a | a ∈ L}, ⋃ b ∈ {b | b ∈ L}, a.cuts b

theorem cuts_finite : (cuts L).Finite := by
  classical
  have hf : {a | a ∈ L}.Finite := L.toFinset.finite_toSet.subset fun _ ha => List.mem_toFinset.mpr ha
  exact hf.biUnion fun a _ => hf.biUnion fun b _ => a.cuts_finite b

theorem cuts_closed {D : Set B.X} (hd : D ∈ cuts L) : IsClosed D := by
  obtain ⟨a, _, h⟩ := mem_iUnion₂.mp hd
  obtain ⟨b, _, _, C, _, rfl⟩ := mem_iUnion₂.mp h
  exact C.isClosed.preimage (a.pair_regular b).continuous

variable {L}

theorem FinitePairs.separate (hf : FinitePairs L Y) (hz : Z ≤ T) (ht : T ≤ Y)
    (hr : Retains L Z Y) (hd : (sum (systems L)).V.data.a Z < (sum (systems L)).V.data.a T) :
    ∃ D ∈ cuts L, (Z : Set B.X) ⊆ D ∧ ¬ (T : Set B.X) ⊆ D := by
  obtain ⟨U, hu, V, hv, he⟩ := (PairDrop.lt_iff (B := B) (systems L) hz).mp hd
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hu
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hv
  have hy := (a.drop_images b (hz.trans ht) (hr a ha) (hr b hb)
    (he.trans_le ((b.pull.plus a.pull).V.domain_mono ht))).1
  rcases hf a ha b hb hy with h | h
  · obtain ⟨D, hD, hzD, htD⟩ := a.separate b h hz ht (hr a ha) (hr b hb) he
    exact ⟨D, mem_iUnion₂.mpr ⟨a, ha, mem_iUnion₂.mpr ⟨b, hb, hD⟩⟩, hzD, htD⟩
  rw [a.pair_rank_swap b Z, a.pair_rank_swap b T] at he
  obtain ⟨D, hD, hzD, htD⟩ := b.separate a h hz ht (hr b hb) (hr a ha) he
  exact ⟨D, mem_iUnion₂.mpr ⟨b, hb, mem_iUnion₂.mpr ⟨a, ha, hD⟩⟩, hzD, htD⟩

end
end ZilberPink.Coordinates.LineProduct
