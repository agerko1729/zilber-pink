import ZilberPink.BKUCrossProjection
import ZilberPink.CodimensionTestFiber

/-!
# Finitely many relative maxima with all line images retained

For each subvariety take the intersection of all pair cuts
containing it. If every strict enlargement would increase the
joint orbit dimension, the subvariety is a component of this
intersection inside the input.
-/

/-!
## A finite set of pair preimages detects retained orbit growth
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

/-! ## Relative optima in a product -/

namespace ZilberPink.Coordinates.LineProduct

open Set WeightedVariation CodimensionTest
noncomputable section
variable {B : ModelObj} {w : ℤ} (L : List (Axis B w)) (Y : Subvariety B.X)

def maxima : Set (Subvariety B.X) :=
  {Z | Z ≤ Y ∧ Retains L Z Y ∧ OrbitGrowth (A := B) (sum (systems L)).V Z Y}

variable {L Y}

theorem FinitePairs.maxima_finite (hf : FinitePairs L Y) : (maxima L Y).Finite := by
  letI := B.M.noetherian
  have hc (S : Set (Set B.X)) (hs : S ⊆ cuts L) :
      (maximalMembers (inside ((Y : Set B.X) ∩ ⋂₀ S))).Finite :=
    finite_maximalMembers_inside (Y.isClosed.inter (isClosed_sInter (fun _ h => cuts_closed L (hs h))))
  apply ((cuts_finite L).powerset.biUnion hc).subset
  rintro Z ⟨hle, hr, hg⟩
  let S := {D ∈ cuts L | (Z : Set B.X) ⊆ D}
  refine mem_iUnion₂.mpr ⟨S, fun _ hd => hd.1, subset_inter hle (subset_sInter (fun _ hd => hd.2)), ?_⟩
  intro T ht hlt
  have hy : T ≤ Y := ht.trans inter_subset_left
  obtain ⟨D, hd, hzD, htD⟩ := hf.separate hlt.le hy hr (hg T hy hlt)
  exact htD ((ht.trans inter_subset_right).trans (sInter_subset_of_mem (show D ∈ S from ⟨hd, hzD⟩)))

variable {s : ℕ} {U : Variation B.M s}

/-- The same bound on the number of candidates applies to
every system locally represented by the joint variation. -/
theorem FinitePairs.represented_maxima_finite (hf : FinitePairs L Y)
    (h : (sum (systems L)).V.LocalHodgeRepresentation U) :
    {Z | Z ≤ Y ∧ Retains L Z Y ∧ OrbitGrowth (A := B) U Z Y}.Finite := by
  apply hf.maxima_finite.subset
  rintro Z ⟨hle, hr, hg⟩
  refine ⟨hle, hr, fun T ht hlt => ?_⟩
  have hi := h.increment B.smooth hlt.le
  have hd := hg T ht hlt
  omega

theorem FinitePairs.special_finite (hf : FinitePairs L Y) :
    {Z ∈ (sum (systems L)).V.pathSpecial | Z ≤ Y ∧ Retains L Z Y}.Finite := by
  rw [(sum (systems L)).V.pathSpecial_eq_smooth B.smooth]
  exact hf.maxima_finite.subset fun _ hz =>
    ⟨hz.2.1, hz.2.2, fun _ _ hlt => (sum (systems L)).V.domain_lt_of_special_smooth B.smooth hz.1 hlt⟩

theorem FinitePairs.optima_finite (hf : FinitePairs L Y) :
    {Z ∈ optima (sum (systems L)).V.data.e (inside (Y : Set B.X)) | Retains L Z Y}.Finite :=
  hf.maxima_finite.subset (fun _ hz => ⟨hz.1.1, hz.2, orbit_growth_source (A := B) hz.1 Subset.rfl⟩)

theorem FinitePairs.represented_optima_finite (hf : FinitePairs L Y)
    (h : (sum (systems L)).V.LocalHodgeRepresentation U) :
    {Z ∈ optima U.data.e (inside (Y : Set B.X)) | Retains L Z Y}.Finite :=
  (hf.represented_maxima_finite h).subset
    (fun _ hz => ⟨hz.1.1, hz.2, orbit_growth_source (A := B) hz.1 Subset.rfl⟩)

theorem FinitePairs.period_optima_finite (hf : FinitePairs L Y) :
    {Z ∈ optima (sum (systems L)).V.data.δ (inside (Y : Set B.X)) | Retains L Z Y}.Finite :=
  hf.optima_finite.subset (fun _ hz => ⟨period_optima_subset (A := B) _ _ hz.1, hz.2⟩)

end
end ZilberPink.Coordinates.LineProduct
