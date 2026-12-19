import ZilberPink.HorizontalCoverSpread
import ZilberPink.SpreadBetti

/-!
# Keeping a regular map on a faithful spread

One existing faithful spread at a marked point suffices
to keep any new regular map to a stable target. The map
itself can kill loops.
-/

namespace ZilberPink.Coordinates

open Function ProjectiveModel

variable (A B : ModelObj) {f : A.X → B.X} (hf : A.M.RegularInCharts B.M f) (hb : B.M.StableOverAlgebraics)

include hf hb in
theorem ModelObj.exists_faithful_spread_map (z : A.X) (h : Nonempty (FaithfulSpread A z)) :
    ∃ (D : FaithfulSpread A z) (g : D.S.X → B.X), D.S.M.RegularInCharts B.M g ∧ g ∘ D.i = f := by
  obtain ⟨R⟩ := h
  let C := R.S.product B
  let F : A.X → C.X := fun x => ⟨R.i x,f x⟩
  have hF : A.M.RegularInCharts C.M F := R.regular_i.segreMk hf
  have hC : C.M.StableOverAlgebraics := R.S.M.stableOverAlgebraics_segre B.M R.stableS hb
  obtain ⟨D,g,hd,hg,he⟩ := A.exists_exact_spread_map C hF hC z
  have hi : Injective D.fiberLoops :=
    D.faithful_of_map R.regular_i R.faithful ((R.S.M.regular_fst B.M).comp hg)
      (funext fun x => congrArg Product.fst (congrFun he x))
  exact ⟨⟨D,hd,hi⟩,Product.snd ∘ g,(R.S.M.regular_snd B.M).comp hg,
    funext fun x => congrArg Product.snd (congrFun he x)⟩

include hf hb in
theorem ModelObj.spreadsMap_iff : A.SpreadsMap B.M f ↔ ∀ z, Nonempty (FaithfulSpread A z) := by
  constructor
  · intro h z
    obtain ⟨D,_⟩ := h z
    exact ⟨D⟩
  exact fun h z => A.exists_faithful_spread_map B hf hb z (h z)

variable {A B} {z : A.X} (D : FaithfulSpread A z)

theorem FaithfulSpread.exists_loops_factor {g : D.S.X → B.X} (hg : D.S.M.RegularInCharts B.M g)
    (he : g ∘ D.i = f) :
    ∃ k : D.total →* B.M.Loops (f z), k.comp D.toPointedSpread.fiberLoops = hf.loops z := by
  subst f
  exact ⟨hg.loops (D.i z),(PathCover.loops_comp hg.onPoints D.regular_i.onPoints _).symm⟩

end ZilberPink.Coordinates
