import ZilberPink.SPProjection

/-!
# Products of irreducible closed sets

The open sets used here are Zariski open in the Segre model.
Continuity in each factor suffices to intersect two open
subsets meeting the product.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Set

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T] {n m : ℕ}
    (M : ProjectiveModel X n) (N : ProjectiveModel T m)

def productSet (A : Set X) (B : Set T) : Set (M.Product N) := {u | u.fst ∈ A ∧ u.snd ∈ B}

theorem isIrreducible_productSet {A : Set X} {B : Set T} (hA : IsIrreducible A) (hB : IsIrreducible B) :
    IsIrreducible (M.productSet N A B) := by
  constructor
  · obtain ⟨x, hx⟩ := hA.nonempty
    obtain ⟨y, hy⟩ := hB.nonempty
    exact ⟨⟨x, y⟩, hx, hy⟩
  · rintro U W hU hW ⟨u, ⟨hx, hy⟩, hu⟩ ⟨v, ⟨ht, hs⟩, hv⟩
    obtain ⟨x, hx', hu', hv'⟩ := hA.2 _ _ (hU.preimage (M.regular_mk_right N u.snd).continuous)
      (hW.preimage (M.regular_mk_right N v.snd).continuous) ⟨u.fst, hx, hu⟩ ⟨v.fst, ht, hv⟩
    obtain ⟨y, hy', hu'', hv''⟩ := hB.2 _ _ (hU.preimage (M.regular_mk_left N x).continuous)
      (hW.preimage (M.regular_mk_left N x).continuous) ⟨u.snd, hy, hu'⟩ ⟨v.snd, hs, hv'⟩
    exact ⟨⟨x, y⟩, ⟨hx', hy'⟩, hu'', hv''⟩

theorem isClosed_productSet {A : Set X} {B : Set T} (hA : IsClosed A) (hB : IsClosed B) :
    IsClosed (M.productSet N A B) :=
  (hA.preimage (M.regular_fst N).continuous).inter (hB.preimage (M.regular_snd N).continuous)

def productVariety (Z : Subvariety X) (Y : Subvariety T) : Subvariety (M.Product N) :=
  ⟨M.productSet N Z Y, M.isIrreducible_productSet N Z.isIrreducible Y.isIrreducible,
    M.isClosed_productSet N Z.isClosed Y.isClosed⟩

@[simp] theorem mem_productVariety (Z : Subvariety X) (Y : Subvariety T) (u : M.Product N) :
    u ∈ (M.productVariety N Z Y : Set (M.Product N)) ↔ u.fst ∈ (Z : Set X) ∧ u.snd ∈ (Y : Set T) := Iff.rfl

variable [IrreducibleSpace X] [IrreducibleSpace T]

instance : IrreducibleSpace (M.Product N) := by
  have he : M.productSet N univ univ = univ := eq_univ_of_forall fun _ => ⟨mem_univ _, mem_univ _⟩
  have h := M.isIrreducible_productSet N (IrreducibleSpace.isIrreducible_univ X)
    (IrreducibleSpace.isIrreducible_univ T)
  rw [he] at h
  exact { isPreirreducible_univ := h.2, toNonempty := ⟨h.nonempty.choose⟩ }

@[simp] theorem productVariety_whole :
    M.productVariety N (whole X) (whole T) = whole (M.Product N) :=
  le_antisymm (le_whole _) (fun _ _ => ⟨mem_univ _, mem_univ _⟩)

end ZilberPink.Coordinates.ProjectiveModel
