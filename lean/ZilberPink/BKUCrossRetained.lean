import ZilberPink.BKUCrossIdeal
import ZilberPink.CodimensionTestFiber
import ZilberPink.PairDropList

/-!
# Preserving projected images under arithmetic enlargement

For a pair, any increase of orbit dimension on the
arithmetic envelope forces a proper monodromy ideal
on nested smooth pieces. Equal individual image closures
make that ideal subdirect. The targets and maps can be
defined over the complex numbers.
-/

namespace ZilberPink.Coordinates

open Set WeightedVariation
noncomputable section

variable {A B C : ModelObj} {Z Y : Subvariety C.X}

private theorem nested_closure {f : C.X → A.X} (hf : C.M.RegularInCharts A.M f)
    (he : hf.imageClosure Z = hf.imageClosure Y)
    (T : SmoothPiece C Y) {R : Subvariety T.B.X} (hr : T.regular.imageClosure R = Z)
    (P : SmoothPiece T.B R) :
    closure (range ((f ∘ T.val) ∘ P.val)) = closure (range (f ∘ T.val)) := by
  rw [P.closure_projection (hf.comp T.regular), T.closure_projection hf, ← he, ← hr]
  change closure ((f ∘ T.val) '' (R : Set T.B.X)) = closure (f '' closure (T.val '' (R : Set T.B.X)))
  rw [image_comp]
  refine Subset.antisymm (closure_mono (image_mono subset_closure)) (closure_minimal ?_ isClosed_closure)
  rintro _ ⟨x, hx, rfl⟩
  exact map_mem_closure hf.continuous hx (fun _ h => mem_image_of_mem _ h)

namespace Variation

variable {r s : ℕ} (V : Variation A.M r) (W : Variation B.M s) (hw : W.weight = V.weight)
    {f : C.X → A.X} {g : C.X → B.X} (hf : C.M.RegularInCharts A.M f) (hg : C.M.RegularInCharts B.M g)

theorem no_proper_product_ideal (h₁ : hf.imageClosure Z = hf.imageClosure Y)
    (h₂ : hg.imageClosure Z = hg.imageClosure Y) :
    ¬ ((V.productSum W hw).pullback (hf.segreMk hg)).ProperMonodromyIdealIn (B := C) Z Y := by
  rintro ⟨T, R, _, hr, P, hp⟩
  obtain ⟨t, _⟩ := (whole P.B.X).isIrreducible.1
  obtain ⟨hlt, hi⟩ := hp t
  exact hlt.ne (V.product_ideal_eq W hw ((hf.segreMk hg).comp T.regular) P.regular t
    (nested_closure hf h₁ T hr P) (nested_closure hg h₂ T hr P) hi)

theorem domain_envelope_of_product_images (hc : C.M.StableOverAlgebraics)
    (h₁ : hf.imageClosure Z = hf.imageClosure (hc.envelope Z))
    (h₂ : hg.imageClosure Z = hg.imageClosure (hc.envelope Z)) :
    let U := (V.productSum W hw).pullback (hf.segreMk hg)
    U.data.a (hc.envelope Z) = U.data.a Z := by
  intro U
  refine le_antisymm (le_of_not_gt fun hh => ?_) (U.domain_mono (hc.le_envelope Z))
  exact V.no_proper_product_ideal W hw hf hg h₁ h₂ (U.properMonodromyIdealIn_envelope hc hh)

end Variation

/-- The regular maps and target models can vary with the slot.
Only their individual image closures need to be preserved. -/
theorem WeightedVariation.domain_envelope_of_images {w : ℤ} (L : List (WeightedVariation C.M w))
    (hc : C.M.StableOverAlgebraics)
    (h : ∀ U ∈ L, ∃ (A : ModelObj) (V : WeightedVariation A.M w)
      (f : C.X → A.X) (hf : C.M.RegularInCharts A.M f),
      U = V.pullback hf ∧ hf.imageClosure Z = hf.imageClosure (hc.envelope Z)) :
    (sum L).V.data.a (hc.envelope Z) = (sum L).V.data.a Z := by
  symm
  apply (PairDrop.eq_iff (B := C) L (hc.le_envelope Z)).mpr
  intro U hU T hT
  obtain ⟨B, W, g, hg, rfl, he⟩ := h U hU
  obtain ⟨A, V, f, hf, rfl, ht⟩ := h T hT
  exact (V.V.domain_envelope_of_product_images W.V (W.weight.trans V.weight.symm) hf hg hc ht he).symm

theorem WeightedVariation.defined_of_images {w : ℤ} (L : List (WeightedVariation C.M w))
    (hc : C.M.StableOverAlgebraics) (hy : Chow.DefinedOverAlgebraics C.M.chow (Y : Set C.X))
    {r : ℕ} {U : Variation C.M r} (hu : (sum L).V.LocalHodgeRepresentation U) (hz : Z ≤ Y)
    (ho : CodimensionTest.OrbitGrowth (A := C) U Z Y)
    (h : ∀ V ∈ L, ∃ (A : ModelObj) (W : WeightedVariation A.M w)
      (f : C.X → A.X) (hf : C.M.RegularInCharts A.M f),
      V = W.pullback hf ∧ hf.imageClosure Z = hf.imageClosure Y) :
    Chow.DefinedOverAlgebraics C.M.chow (Z : Set C.X) := by
  have hl := hc.le_envelope Z
  have hr := hc.envelope_le hy hz
  have he : (sum L).V.data.a (hc.envelope Z) = (sum L).V.data.a Z := by
    apply domain_envelope_of_images L hc
    intro V hV
    obtain ⟨A,W,f,hf,hW,hi⟩ := h V hV
    refine ⟨A,W,f,hf,hW,le_antisymm (closure_mono (image_mono hl)) ?_⟩
    rw [hi]
    exact closure_mono (image_mono hr)
  have hi := hu.increment C.smooth hl
  apply (hc.envelope_eq_iff Z).mp
  rcases hl.eq_or_lt with heq | hlt
  · exact heq.symm
  have hd := ho _ hr hlt
  omega

end
end ZilberPink.Coordinates
