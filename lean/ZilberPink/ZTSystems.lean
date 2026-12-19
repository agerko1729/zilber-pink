import ZilberPink.ZTFinite

/-!
# Finite lists of rational local systems and full monodromy variations

In weight zero with full monodromy Lie algebra, the
rational identification respects the Hodge splittings.
-/

namespace ZilberPink.Coordinates.TraceBound

open Set

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ} {M : ProjectiveModel X n}
    (hs : M.Smooth) {Y : Type*} [TopologicalSpace Y] (e : Y ≃ₜ M.Points) (w : Y) (r : ℕ)
    {S : Set (FundamentalGroup Y w)} (hS : S.Finite) (hg : Submonoid.closure S = ⊤)

include hs e hS hg

theorem finite_systems : ∃ L : Finset (Variation M r), ∀ V : Variation M r,
    ∃ W ∈ L, Nonempty (V.RationalTransportIso W) := by
  obtain ⟨L, _, h⟩ := finite_representatives hs e w r hS hg univ
  refine ⟨L, fun V => ?_⟩
  obtain ⟨W, hW, he⟩ := h V (mem_univ _)
  exact ⟨W, hW, V.rationalIso_of_pointed W e w hs he⟩

theorem finite_full_variations :
    ∃ L : Finset (Variation M r), (∀ W ∈ L, W.weight = 0 ∧ W.FullMonodromyLie hs (M.value (e w))) ∧
      ∀ V : Variation M r, V.weight = 0 → V.FullMonodromyLie hs (M.value (e w)) →
        ∃ W ∈ L, ∃ J : V.RationalTransportIso W, ∀ (x : X) (p : ℤ),
          (J.change x).l.mulVec '' piece V.label (V.H x x) p = piece W.label (W.H x x) p := by
  let A := {W : Variation M r | W.weight = 0 ∧ W.FullMonodromyLie hs (M.value (e w))}
  obtain ⟨L, hL, h⟩ := finite_representatives hs e w r hS hg A
  refine ⟨L, fun W hW => hL hW, fun V hv hV => ?_⟩
  obtain ⟨W, hW, he⟩ := h V ⟨hv,hV⟩
  exact ⟨W,hW,V.exists_hodgeIdentification_of_loop_trace W (M.value (e w)) hs
    hv (hL hW).1 hV (hL hW).2 (V.path_trace_of_pointed W e w he)⟩

end ZilberPink.Coordinates.TraceBound
