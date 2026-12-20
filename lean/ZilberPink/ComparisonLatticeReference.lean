import ZilberPink.ComparisonImagesMarking
import ZilberPink.ComparisonImagesEnd

/-!
# Changing the reference in polynomial marked height

A path to the new reference gives a single integral change for
every subvariety in the estimate.
-/

namespace ZilberPink.Coordinates.Variation

noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {z u : X} {Z : Subvariety X}

def GenericMark.rebase (s : V.GenericMark z Z) (γ : Path (M.point z) (M.point u)) : V.GenericMark u Z where
  x := s.x
  mem := s.mem
  generic := s.generic
  e := V.transportChange γ * s.e
  integral := RationalChange.integral_comp (V.transportChange_integral γ) s.integral
  isometry v w := by
    rw [RationalChange.mul_l,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
    exact (V.transportChange_isometry γ _ _).trans (s.isometry v w)

theorem GenericMark.rebase_frame (s : V.GenericMark z Z) (γ : Path (M.point z) (M.point u)) :
    (s.rebase γ).frame = (V.transportChange γ).l * s.frame :=
  mul_assoc _ _ _

theorem rebase_height (V : Variation M r) (γ : Path (M.point z) (M.point u)) :
    ∃ N : ℕ, ∀ (Z : Subvariety X) (s : V.GenericMark z Z), (s.rebase γ).height ≤ (2+s.height)^N := by
  obtain ⟨N,hN⟩ := (V.transportChange γ).basisHeight_map V.weight V.label V.testFormat.1 V.testFormat.2
  refine ⟨N,fun Z s => ?_⟩
  have h := (s.rebase γ).polarized
  change Tensor.basisHeight V.weight V.label (s.rebase γ).frame V.testFormat.1 V.testFormat.2 ≤ _
  rw [s.rebase_frame] at h ⊢
  exact hN s.polarized h

theorem PolynomialMarkedHeight.at_reference (h : V.PolynomialMarkedHeight) (u : X) :
    ∃ d : ℕ, ∀ Z : Subvariety X, Chow.DefinedOverAlgebraics M.chow (Z : Set X) →
      ∃ s : V.GenericMark u Z, s.height ≤ (2+M.chartCost Z)^d := by
  obtain ⟨z,d,hd⟩ := h
  letI := M.pathConnected_points
  let γ := PathConnectedSpace.somePath (M.point z) (M.point u)
  obtain ⟨N,hN⟩ := V.rebase_height γ
  refine ⟨(3+d)*N,fun Z hZ => ?_⟩
  obtain ⟨s,h⟩ := hd Z hZ
  refine ⟨s.rebase γ,(hN _ s).trans ?_⟩
  rw [pow_mul]
  apply Nat.pow_le_pow_left
  have h₁ : 1 ≤ (2+M.chartCost Z)^d := one_le_pow₀ (by omega)
  exact (show 2+s.height ≤ 3*(2+M.chartCost Z)^d by omega).trans (IntegralImages.mul_pow_le (by omega) 3 d)

end
end ZilberPink.Coordinates.Variation
