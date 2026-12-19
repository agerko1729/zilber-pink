import ZilberPink.PeriodOpenDrop
import ZilberPink.SPDimension
import ZilberPink.ABAPower

/-!
# Adding two orbit drops measured by different Hodge quotients
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open ProjectiveModel
variable {A B : ModelObj} (Y : Subvariety A.X) (Z : Subvariety B.X)

theorem product_image_fst : (A.M.regular_fst B.M).imageClosure (A.M.productVariety B.M Y Z) = Y := by
  apply le_antisymm (show _ ≤ Y from closure_minimal (image_subset_iff.mpr (fun _ h => h.1)) Y.isClosed)
  obtain ⟨z,hz⟩ := Z.isIrreducible.nonempty
  exact fun y hy => subset_closure ⟨⟨y,z⟩,⟨hy,hz⟩,rfl⟩

theorem product_image_snd : (A.M.regular_snd B.M).imageClosure (A.M.productVariety B.M Y Z) = Z := by
  apply le_antisymm (show _ ≤ Z from closure_minimal (image_subset_iff.mpr (fun _ h => h.2)) Z.isClosed)
  obtain ⟨y,hy⟩ := Y.isIrreducible.nonempty
  exact fun z hz => subset_closure ⟨⟨y,z⟩,⟨hy,hz⟩,rfl⟩

namespace Variation

variable {r s t : ℕ} (U : Variation A.M r) (V : Variation B.M s)
    (W : Variation (A.M.segre B.M) t)

theorem source_defect_sdim {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
    {m k : ℕ} {M : ProjectiveModel X m} (J : Variation M k) (C : Subvariety X) :
    J.data.e C = J.data.a C - sdim C := rfl

/-- The two quotients may share a common constant summand. Compare
first with one factor unrestricted, then with the other restricted. -/
theorem defect_drop_product
    (hU : W.LocalHodgeRepresentation (U.pullback (A.M.regular_fst B.M)))
    (hV : W.LocalHodgeRepresentation (V.pullback (A.M.regular_snd B.M))) :
    U.data.e (whole A.X) - U.data.e Y + (V.data.e (whole B.X) - V.data.e Z) ≤
      W.data.e (whole (A.M.Product B.M)) - W.data.e (A.M.productVariety B.M Y Z) := by
  let P := A.M.productVariety B.M
  have hs := A.M.smooth_segre B.M A.smooth B.smooth
  have h₁ := hU.increment hs (show P Y (whole B.X) ≤ P (whole A.X) (whole B.X) from
    fun _ hx => ⟨mem_univ _,hx.2⟩)
  have h₂ := hV.increment hs (show P Y Z ≤ P Y (whole B.X) from fun _ hx => ⟨hx.1,mem_univ _⟩)
  simp only [P,(U.pullback_ranks _ A.smooth _).2,product_image_fst] at h₁
  simp only [P,(V.pullback_ranks _ B.smooth _).2,product_image_snd] at h₂
  rw [← A.M.productVariety_whole B.M]
  simp only [source_defect_sdim,A.M.sdim_productVariety]
  omega

end Variation
end
end ZilberPink.Coordinates
