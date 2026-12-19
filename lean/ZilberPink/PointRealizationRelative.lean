import ZilberPink.OrbitBoundDominance
import ZilberPink.PeriodExcessOptima
import ZilberPink.TRComposition
import ZilberPink.ArcResolutionDone
import ZilberPink.SmoothSpecial

/-!
# Equality of orbit ranks along a dominant correspondence

For a local Hodge representation the difference of the two
orbit dimensions is nonnegative and monotone. Its zero locus
is a countable union of special subvarieties of the source.
-/

namespace ZilberPink.Coordinates.Variation

open Set Function

variable {A B : ModelObj} {r s t : ℕ}
    {V : Variation A.M r} {U : Variation B.M s} {J : Variation B.M t}

theorem LocalHodgeRepresentation.orbit_eq_below (h : J.LocalHodgeRepresentation U)
    {C Y : Subvariety B.X} (hc : J.data.a C = U.data.a C) (hy : Y ≤ C) :
    J.data.a Y = U.data.a Y := by
  have hh := h.increment B.smooth hy
  have hl := h.orbit_le Y
  omega

theorem LocalHodgeRepresentation.orbit_eq_iff_special (h : J.LocalHodgeRepresentation U) (x : B.X) :
    J.pointOrbitRank x = U.pointOrbitRank x ↔
    ∃ C ∈ J.data.special, x ∈ (C : Set B.X) ∧ J.data.a C = U.data.a C := by
  letI := B.M.t1
  rw [← J.domain_point,← U.domain_point]
  constructor
  · intro he
    obtain ⟨C,hC,hx,hg⟩ := J.exists_special_above B.smooth.1 (point x)
    have ha := J.domain_eq_smooth B.smooth hx hg.symm
    have hl := U.domain_mono hx
    have hu := h.orbit_le C
    exact ⟨C,hC,hx rfl,by omega⟩
  rintro ⟨C,_,hx,he⟩
  exact h.orbit_eq_below he (singleton_subset_iff.mpr hx)

variable {f : B.X → A.X} (hf : B.M.RegularInCharts A.M f)

/-- Dominance is required only on the specified subvariety.
Neither the correspondence nor its projections need be smooth
or generically finite. -/
theorem openOrbitBound_of_correspondence (hU : U.FiniteOptima)
    (hv : J.LocalHodgeRepresentation (V.pullback hf)) (hu : J.LocalHodgeRepresentation U)
    {C : Subvariety B.X} (he : J.data.a C = U.data.a C) (hd : hf.imageClosure C = whole A.X) :
    V.OpenOrbitBound := by
  obtain ⟨P⟩ := B.exists_smoothPiece C
  have hr : DenseRange (f ∘ P.val) := by
    have hh : f '' (C : Set B.X) ⊆ closure (range (f ∘ P.val)) := by
      rw [← P.closure_range,range_comp]
      exact image_closure_subset_closure_image hf.continuous
    intro x
    apply closure_minimal hh isClosed_closure
    change x ∈ (hf.imageClosure C : Set A.X)
    rw [hd]
    exact mem_univ x
  apply (V.openOrbitBound_iff_pullback (hf.comp P.regular) hr).mpr
  have ht : (U.pullback P.regular).OpenOrbitBound :=
    openOrbitBound_of_numerical_nondense P.B.smooth
      ((U.pullback P.regular).numerical_nondense_of_finiteOptima (hU.regular_pullback P.regular B.smooth))
  have hj : (J.pullback P.regular).OpenOrbitBound := by
    apply ht.shift (c := 0)
    intro Y
    rw [add_zero,(J.pullback_ranks P.regular B.smooth Y).2,(U.pullback_ranks P.regular B.smooth Y).2]
    apply hu.orbit_eq_below he
    change closure (P.val '' (Y : Set P.B.X)) ⊆ (C : Set B.X)
    rw [← P.closure_range]
    exact closure_mono (image_subset_range _ _)
  exact hj.representation P.B.smooth (hv.pullback P.regular)

end ZilberPink.Coordinates.Variation
