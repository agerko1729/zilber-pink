import ZilberPink.ACEIntrinsic
import ZilberPink.ACCBoundedRows
import ZilberPink.AAWEstimate

/-!
# Polynomial intrinsic height from detection in one degree

The hypothesis concerns an auxiliary dyadic action with
matching integral equations. This file does not construct
the action or establish arithmetic detection.
-/

namespace ZilberPink.Coordinates.Variation

open Set Filter Tensor DyadicOrbit.MatrixRows DyadicOrbit.ShortRows
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (z : X) (I : Ultrafilter ℕ) (u : ℕ → ℕ) (Z : ℕ → Subvariety X)

def DetectedMarkings : Prop :=
  ∃ (s : ∀ i, V.GenericMark z (Z i)) (Γ : ℕ → Type) (_ : ∀ i, Group (Γ i))
    (τ : ∀ i, Γ i →* Matrix (Fin r) (Fin r) ℤ_[2]) (m : ℕ → ℕ),
      (∀ᶠ i in (I : Filter ℕ), u i ≤ 2^(m i)) ∧
      (∀ᶠ i in (I : Filter ℕ), EquationsAgree (τ i) V.rowDegree (s i).group) ∧
      InvariantDetection I u m (fun i => coefficientAction (τ i) V.rowDegree)

def HasHeightDetection : Prop :=
  ∃ z : X, ∀ (I : Ultrafilter ℕ) (u : ℕ → ℕ) (Z : ℕ → Subvariety X),
    (I : Filter ℕ) ≤ atTop → Tendsto u (I : Filter ℕ) atTop →
    (∀ i, Chow.DefinedOverAlgebraics M.chow (Z i : Set X)) →
    Subpower I (M.chartCost ∘ Z) u → V.DetectedMarkings z I u Z

variable {V z I u Z}

theorem DetectedMarkings.subpower (h : V.DetectedMarkings z I u Z) (hs : M.Smooth)
    (hu : Tendsto u (I : Filter ℕ) atTop) : Subpower I (V.intrinsicHeight ∘ Z) u := by
  obtain ⟨s,Γ,g,τ,m,hm,he,hd⟩ := h
  letI := g
  obtain ⟨H,hH,hb⟩ := boundedRows_of_detection hu hm hd (Eventually.of_forall fun i => (s i).rational) he
  obtain ⟨C,_,hC⟩ := V.height_of_boundedRows z hs
  let q := V.testDimension
  have ht : Subpower I (fun i => actionBound q (H i)) u := by
    have h₂ := subpower_const hu 2
    have hh := Subpower.add hu h₂ ((subpower_const hu (1+q)).mul hH)
    exact Subpower.add hu h₂ (((subpower_const hu (1+2*q)).mul hh).pow (3^q))
  exact subpower_of_le ((subpower_const hu C).mul ht) (hb.mono fun i hi => hC _ (s i) _ hi)

theorem HasHeightDetection.polynomial (h : V.HasHeightDetection) (hs : M.Smooth) :
    ∃ N : ℕ, ∀ Z : Subvariety X, Chow.DefinedOverAlgebraics M.chow (Z : Set X) →
      V.intrinsicHeight Z ≤ (2 + M.chartCost Z)^N := by
  obtain ⟨z,h⟩ := h
  have hh : V.HasIntrinsicEstimate univ := fun I u Z hi hu hZ _ hc =>
    (h I u Z hi hu (fun i => (hZ i).2) hc).subpower hs hu
  obtain ⟨N,hN⟩ := (V.hasIntrinsicEstimate_iff_polynomial univ).mp hh
  exact ⟨N,fun Z => hN Z (subset_univ _)⟩

end
end ZilberPink.Coordinates.Variation
