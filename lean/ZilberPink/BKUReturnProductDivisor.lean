import ZilberPink.ProductOrbitDrop

/-! A divisor failing to dominate one factor is pulled back from that factor. -/

namespace ZilberPink.Coordinates.RankOneProducts

open Set
variable {A B : ModelObj} {Y : Subvariety (A.product B).X}

theorem classify_divisor (hd : sdim (whole (A.product B).X) ≤ sdim Y + 1) :
    ((A.M.regular_fst B.M).imageClosure Y = whole A.X ∧ (A.M.regular_snd B.M).imageClosure Y = whole B.X) ∨
    (∃ Z, Y = A.M.productVariety B.M Z (whole B.X)) ∨
    (∃ Z, Y = A.M.productVariety B.M (whole A.X) Z) := by
  have he {Z : Subvariety (A.product B).X} (h : Y ≤ Z) (hz : Z ≠ whole (A.product B).X) : Y = Z := by
    by_contra hn
    have hi := sdim_strictMono (A.product B).smooth.1
    have hl := hi (lt_of_le_of_ne h hn)
    have hu := hi (lt_of_le_of_ne (le_whole Z) hz)
    omega
  let f := A.M.regular_fst B.M
  let g := A.M.regular_snd B.M
  by_cases h₁ : f.imageClosure Y = whole A.X
  · by_cases h₂ : g.imageClosure Y = whole B.X
    · exact .inl ⟨h₁,h₂⟩
    refine .inr (.inr ⟨g.imageClosure Y, he (fun u hu => ?_) ?_⟩)
    · exact ⟨mem_univ _, subset_closure ⟨u,hu,rfl⟩⟩
    intro hh
    apply h₂
    exact (product_image_snd (whole A.X) _).symm.trans
      ((congrArg g.imageClosure (hh.trans (A.M.productVariety_whole B.M).symm)).trans (product_image_snd _ _))
  refine .inr (.inl ⟨f.imageClosure Y, he (fun u hu => ?_) ?_⟩)
  · exact ⟨subset_closure ⟨u,hu,rfl⟩, mem_univ _⟩
  intro hh
  apply h₁
  exact (product_image_fst _ (whole B.X)).symm.trans
    ((congrArg f.imageClosure (hh.trans (A.M.productVariety_whole B.M).symm)).trans (product_image_fst _ _))

end ZilberPink.Coordinates.RankOneProducts
