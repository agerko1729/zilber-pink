import ZilberPink.ComparisonImagesBases
import ZilberPink.DyadicIndexCompact
import ZilberPink.DyadicIndexMarkers
import ZilberPink.TRProjection
import ZilberPink.HorizontalJetHeight

/-!
# Transferring arithmetic height tests to local representations

The transfer of the optimal height test requires that every target
optimum meet a fixed compact set. On a compact base the full
height comparison test also transfers.
-/

namespace ZilberPink.Coordinates.Variation

open Set IntegralImages
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r s : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {W : Variation M s}

theorem LocalLinearLieImage.arithmetic_height (h : V.LocalLinearLieImage W) (hs : M.Smooth)
    {K : Set M.Points} (hK : IsCompact K) {A : Set (Subvariety X)} {d : ℕ}
    (hd : ∀ Z ∈ A, V.intrinsicHeight Z ≤ (2+M.chartCost Z)^d) :
    ∃ N : ℕ, ∀ Z ∈ A, (K ∩ M.value ⁻¹' (Z : Set X)).Nonempty →
      W.intrinsicHeight Z ≤ (2+M.chartCost Z)^N := by
  obtain ⟨N,hN⟩ := h.height_on_compact hs hK
  refine ⟨(3+d)*N,fun Z hZ he => ?_⟩
  rw [pow_mul]
  apply (hN Z he).trans
  apply Nat.pow_le_pow_left
  have ha : 1 ≤ (2+M.chartCost Z)^d := one_le_pow₀ (by omega)
  have hb := hd Z hZ
  exact (show 2+V.intrinsicHeight Z ≤ 3*(2+M.chartCost Z)^d by omega).trans (mul_pow_le (by omega) 3 _)

theorem LocalHodgeRepresentation.optimalHeightBound (h : V.LocalHodgeRepresentation W) (hs : M.Smooth)
    {K : Set M.Points} (hK : IsCompact K) {A : Set X} (ha : V.OptimalHeightBound A)
    (hm : ∀ Z ∈ optima W.data.e (M.arithmeticInside A), (K ∩ M.value ⁻¹' (Z : Set X)).Nonempty) :
    W.OptimalHeightBound A := by
  obtain ⟨d,hd⟩ := ha
  obtain ⟨N,hN⟩ := h.linearLieImage.arithmetic_height hs hK hd
  exact ⟨N,fun Z hZ => hN Z (h.optima_subset hs _ hZ) (hm Z hZ)⟩

theorem LocalLinearLieImage.compact_comparison (h : V.LocalLinearLieImage W) (hs : M.Smooth)
    (hk : M.ClassicallyCompact) (hv : V.HasHeightComparison) : W.HasHeightComparison := by
  letI := M.compactSpace_points_iff.mpr hk
  obtain ⟨d,hd⟩ := hv.localGroup.polynomial hs
  obtain ⟨N,hN⟩ := h.arithmetic_height hs isCompact_univ
    (A:={Z : Subvariety X | Chow.DefinedOverAlgebraics M.chow (Z : Set X)}) hd
  apply W.hasHeightComparison_iff_detection.mpr
  apply HasLocalGroupDetection.detection
  apply (W.hasLocalGroupDetection_iff_compact hs hk).mpr
  refine ⟨N,fun Z hZ => hN Z hZ ?_⟩
  obtain ⟨x,hx⟩ := Z.isIrreducible.1
  exact ⟨M.point x,mem_univ _,hx⟩

end
end ZilberPink.Coordinates.Variation
