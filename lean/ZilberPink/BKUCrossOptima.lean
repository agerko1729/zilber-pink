import ZilberPink.BKUCrossSingle

/-!
# Relative optima with one exceptional pair of projections
-/

namespace ZilberPink.Coordinates.LineProduct

open Set WeightedVariation PairLoss
noncomputable section
variable {B : ModelObj} {w : ℤ} {L : List (Axis B w)} {Y : Subvariety B.X}
    {a b : Axis B w} {r : ℕ} {V : Variation B.M r}

theorem ExceptPair.represented_optima (hf : ExceptPair L Y a b) (hh : (a.curvesTwo b).Finite)
    (hv : (sum (systems L)).V.LocalHodgeRepresentation V) :
    {Z ∈ optima V.data.e (inside (Y : Set B.X)) | Retains L Z Y}.Finite := by
  letI := B.M.noetherian
  let F := cuts L ∪ a.doubleCuts b
  have he : F.Finite := (cuts_finite L).union (hh.image _)
  have hd (D : Set B.X) (h : D ∈ F) : IsClosed D :=
    h.elim (cuts_closed L) (a.doubleCuts_closed b)
  have hc (S : Set (Set B.X)) (hs : S ⊆ F) :
      (maximalMembers (inside ((Y : Set B.X) ∩ ⋂₀ S))).Finite :=
    finite_maximalMembers_inside (Y.isClosed.inter (isClosed_sInter (fun D h => hd D (hs h))))
  apply (he.powerset.biUnion hc).subset
  rintro Z ⟨⟨hle, ho⟩, hr⟩
  let S := {D ∈ F | (Z : Set B.X) ⊆ D}
  refine mem_iUnion₂.mpr ⟨S, fun _ h => h.1, subset_inter hle (subset_sInter (fun _ h => h.2)), ?_⟩
  intro T ht hlt
  have hy : T ≤ Y := ht.trans inter_subset_left
  have h₁ := ho T hy hlt
  have h₂ := sdim_strictMono B.smooth.1 hlt
  have h₃ := hv.increment B.smooth hlt.le
  simp only [Variation.source_defect_sdim] at h₁
  have h₄ : 2 ≤ loss (B := B) (sum (systems L)) Z T := by unfold loss; omega
  obtain ⟨D, h, hzD, htD⟩ := hf.separate hlt.le hy hr h₄
  exact htD ((ht.trans inter_subset_right).trans (sInter_subset_of_mem (show D ∈ S from ⟨h, hzD⟩)))

theorem ExceptPair.optima_finite (hf : ExceptPair L Y a b) (hh : (a.curvesTwo b).Finite) :
    {Z ∈ optima (sum (systems L)).V.data.e (inside (Y : Set B.X)) | Retains L Z Y}.Finite :=
  hf.represented_optima hh (.refl _)

/-- Only one potentially exceptional pair is possible if
no more than two of the projected inputs vary. -/
theorem exceptPair_of_varies (h : ∀ c ∈ L, c.varies Y → c = a ∨ c = b) : ExceptPair L Y a b := by
  intro c hc d hd hne he
  have h₁ : c.varies Y := by
    apply (c.varies_iff Y).mpr
    rw [← c.fst_image d Y, he]
    refine le_antisymm (le_whole _) fun x _ => ?_
    obtain ⟨y, _⟩ := (whole (AffineLine.Space d.P)).isIrreducible.1
    exact subset_closure ⟨⟨x, y⟩, mem_univ _, rfl⟩
  have h₂ : d.varies Y := by
    apply (d.varies_iff Y).mpr
    rw [← c.snd_image d Y, he]
    refine le_antisymm (le_whole _) fun x _ => ?_
    obtain ⟨y, _⟩ := (whole (AffineLine.Space c.P)).isIrreducible.1
    exact subset_closure ⟨⟨y, x⟩, mem_univ _, rfl⟩
  right
  right
  rcases h c hc h₁ with hu | hu <;> rcases h d hd h₂ with hv | hv
  · exact (hne (hu.trans hv.symm)).elim
  · exact .inl ⟨hu, hv⟩
  · exact .inr ⟨hu, hv⟩
  exact (hne (hu.trans hv.symm)).elim

end
end ZilberPink.Coordinates.LineProduct
