import ZilberPink.ComparisonTensorLengths
import ZilberPink.ComparisonTensorPath
import ZilberPink.ComparisonTensorQuotient
import ZilberPink.ComparisonImagesConclusion

/-!
# Intrinsic height of a rational Hodge quotient

One fixed format of the source is enough, namely the format
selected by the rank and Hodge indices of the target. The
result does not use compactness.
-/

namespace ZilberPink.Coordinates.Variation

open Tensor Set IntegralImages
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r s : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {W : Variation M s}

theorem LocalHodgeQuotient.intrinsic_of_lengths (h : V.LocalHodgeQuotient W) (hs : M.Smooth) :
    ∃ d : ℕ, ∀ (Z : Subvariety X) (H : ℕ),
      (∀ x ∈ (Z : Set X), V.dimPointLie x = V.data.g Z →
        FormatLengths V.weight V.label (V.Q x) (V.H x x) W.testFormat.1 W.testFormat.2 H) →
      W.intrinsicHeight Z ≤ d*H := by
  letI := M.pathConnected_points
  obtain ⟨z,P,hP⟩ := h.transported hs
  obtain ⟨d,hd⟩ := P.uniform_length_quotient (V.Q z) (W.Q z) V.weight V.label W.label
  refine ⟨d,fun Z H hH => ?_⟩
  obtain ⟨x,hx,hv,hw⟩ := h.joint_max hs Z
  let γ := PathConnectedSpace.somePath (M.point x) (M.point z)
  apply W.intrinsicHeight_le
  apply (W.intrinsicBound_transport_iff hs hx hw _ (W.transportChange_integral γ) (W.transportChange_isometry γ) _).mpr
  have hl := (hH x hx hv).transport _ (V.transportChange_integral γ) (V.transportChange_isometry γ)
  have hp := W.polarized_transportedFrame γ
  rw [testFormat,← h.1] at hl
  rw [← h.1] at hp ⊢
  exact hd (V.polarized_transportedFrame γ) hp (hP x γ) hl.1 hl.2

theorem LocalHodgeQuotient.intrinsic_of_same_format (h : V.LocalHodgeQuotient W) (hs : M.Smooth)
    (he : V.testFormat = W.testFormat) :
    ∃ d : ℕ, ∀ Z : Subvariety X, W.intrinsicHeight Z ≤ d*V.intrinsicHeight Z := by
  obtain ⟨d,hd⟩ := h.intrinsic_of_lengths hs
  refine ⟨d,fun Z => hd Z _ (fun x hx hv => ?_)⟩
  rw [← he]
  exact (V.intrinsicBound_iff hs hx hv _).mp (V.intrinsicHeight_spec Z)

theorem LocalHodgeQuotient.intrinsic_of_marked_basis (h : V.LocalHodgeQuotient W) (hs : M.Smooth)
    (Q : Matrix (Fin r) (Fin r) ℚ) (N : ℕ → ℕ → ℕ) :
    ∃ d : ℕ, ∀ (Z : Subvariety X) {b : ℕ}, 2 ≤ b →
      (∀ x ∈ (Z : Set X), V.dimPointLie x = V.data.g Z → V.MarkedBasisBound Q x (fun m k => b^N m k)) →
      W.intrinsicHeight Z ≤ b^d := by
  obtain ⟨d,hd⟩ := h.intrinsic_of_lengths hs
  obtain ⟨k,hk⟩ := V.formatLengths_of_marked Q N W.testFormat.1 W.testFormat.2
  exact ⟨d+k,fun Z _ hb hh => (hd Z _ (fun x hx hv => hk hb (hh x hx hv))).trans (mul_pow_le hb d k)⟩

theorem LocalHodgeQuotient.intrinsic_of_mark (h : V.LocalHodgeQuotient W) (hs : M.Smooth) (z : X) :
    ∃ d : ℕ, ∀ (Z : Subvariety X) (t : V.GenericMark z Z), W.intrinsicHeight Z ≤ (2+t.height)^d := by
  obtain ⟨N,hN⟩ := V.genericMark_bases hs
  obtain ⟨d,hd⟩ := h.intrinsic_of_marked_basis hs (V.Q z) N
  exact ⟨d,fun Z t => hd Z (Nat.le_add_right ..) (hN z Z t)⟩

theorem LocalHodgeQuotient.arithmetic_height (h : V.LocalHodgeQuotient W) (hs : M.Smooth) (hv : V.HasHeightComparison) :
    ∃ d : ℕ, ∀ Z : Subvariety X, Chow.DefinedOverAlgebraics M.chow (Z : Set X) →
      W.intrinsicHeight Z ≤ (2+M.chartCost Z)^d := by
  obtain ⟨z⟩ := (inferInstance : Nonempty X)
  obtain ⟨N,hN⟩ := (V.hasHeightComparison_iff_all_bases hs z).mp hv
  obtain ⟨d,hd⟩ := h.intrinsic_of_marked_basis hs (V.Q z) N
  exact ⟨d,fun Z hZ => hd Z (Nat.le_add_right ..) (hN Z hZ)⟩

theorem LocalHodgeQuotient.optimalHeightBound (h : V.LocalHodgeQuotient W) (hs : M.Smooth)
    (hv : V.HasHeightComparison) (A : Set X) : W.OptimalHeightBound A := by
  obtain ⟨d,hd⟩ := h.arithmetic_height hs hv
  exact ⟨d,fun Z hZ => hd Z hZ.1.2⟩

end
end ZilberPink.Coordinates.Variation
