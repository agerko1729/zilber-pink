import ZilberPink.ComparisonLatticeHeight
import ZilberPink.ComparisonLatticeSum
import ZilberPink.RemarkingTransport

/-!
# Change of lattice on all external powers

Height comparison is unaffected by pointwise polarized isogeny
of the original variations, including arbitrary rational changes
of lattice retaining the reference polarization.
-/

namespace ZilberPink.Coordinates

noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    {w : ℤ} {z : X} {e : RationalChange r} {c : ℂ}

namespace Variation

variable {V W : Variation M r}

theorem PathIsogeny.pointwise (h : V.PathIsogeny W z e c) : V.PolarizedIsogenies W := by
  letI := M.pathConnected_points
  refine ⟨h.weight,fun x => ?_⟩
  let γ := PathConnectedSpace.somePath (M.point x) (M.point z)
  exact ⟨_,c,h.nonzero,h.along γ⟩

theorem ReferenceLattice.pathIsogeny (D : V.ReferenceLattice z) (hs : M.Smooth) (hQ : D.Q = V.Q z) :
    V.PathIsogeny (D.variation hs) z D.e 1 := by
  refine ⟨rfl,one_ne_zero,RationalChange.scalesPairing_one ?_,fun x γ => ?_⟩
  · intro v u
    change pairing (D.e.pushPairing D.Q) _ _ = _
    rw [D.e.pushPairing_isometry,hQ]
  rw [D.transportedFrame hs γ]
  exact D.e.torusMatch_mul _ _ (V.transportedFrame γ).property

theorem ReferenceLattice.comparison_iff (D : V.ReferenceLattice z) (hs : M.Smooth) (hQ : D.Q = V.Q z) :
    V.HasHeightComparison ↔ (D.variation hs).HasHeightComparison :=
  (D.pathIsogeny hs hQ).comparison_iff

end Variation

theorem WeightedVariation.IsogenyAtScale.comparison_iff {V W : WeightedVariation M w}
    (h : WeightedVariation.IsogenyAtScale c V W) (hc : c ≠ 0) (hs : M.Smooth) :
    V.V.HasHeightComparison ↔ W.V.HasHeightComparison := by
  cases h with
  | mk A B hA hB h =>
    have he : A.PolarizedIsogenies B := by
      refine ⟨hA.trans hB.symm,fun x => ?_⟩
      obtain ⟨f,hq,ht⟩ := h x
      exact ⟨f,c,hc,hq,by rwa [hA,hB]⟩
    exact he.comparison_iff hs

namespace ModelObj

variable (D B : ModelObj) {V W : Variation B.M r} (hV : V.weight = w) (hW : W.weight = w)

theorem power_comparison_iff_of_isogenies (h : V.PolarizedIsogenies W) (k : ℕ) :
    (D.joint B ⟨r,V,hV⟩ k).V.HasHeightComparison ↔ (D.joint B ⟨r,W,hW⟩ k).V.HasHeightComparison := by
  obtain ⟨c,hc,he⟩ := WeightedVariation.IsogenyAtScale.of_pointwise B.smooth hV hW h
  exact (he.joint D B k).comparison_iff hc (D.power B k).smooth

theorem power_comparison_iff_of_lattice {b : B.X} (L : V.ReferenceLattice b) (hq : L.Q = V.Q b) (k : ℕ) :
    (D.joint B ⟨r,V,hV⟩ k).V.HasHeightComparison ↔
      (D.joint B ⟨r,L.variation B.smooth,hV⟩ k).V.HasHeightComparison :=
  D.power_comparison_iff_of_isogenies B (W:=L.variation B.smooth) hV hV (L.pathIsogeny B.smooth hq).pointwise k

end ModelObj
end
end ZilberPink.Coordinates
