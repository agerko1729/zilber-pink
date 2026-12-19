import ZilberPink.ACGAgreement
import ZilberPink.ACEDetection
import ZilberPink.ACFDetection

/-!
# From line and marker comparisons to polynomial height

A single degree suffices for the polynomial cost
bound. On the dyadic side only the coefficient
representation in that degree is tested.
-/

namespace ZilberPink.Coordinates.Variation

open Set Filter Tensor DyadicOrbit.MatrixRows DyadicOrbit.SubspaceDetection
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (z : X) (I : Ultrafilter ℕ) (u : ℕ → ℕ) (Z : ℕ → Subvariety X)

def ComparedMarkings : Prop :=
  ∃ (s : ∀ i, V.GenericMark z (Z i)) (Γ : ℕ → Type) (_ : ∀ i, Group (Γ i))
    (τ : ∀ i, Γ i →* Matrix (Fin r) (Fin r) ℤ_[2]),
      (∀ᶠ i in (I : Filter ℕ), LineComparison (τ i) V.weight V.label (s i).frame V.rowDegree) ∧
      MarkerComparison I u (fun i => coefficientAction (τ i) V.rowDegree)

def HasHeightComparison : Prop :=
  ∃ z : X, ∀ (I : Ultrafilter ℕ) (u : ℕ → ℕ) (Z : ℕ → Subvariety X),
    (I : Filter ℕ) ≤ atTop → Tendsto u (I : Filter ℕ) atTop →
    (∀ i, Chow.DefinedOverAlgebraics M.chow (Z i : Set X)) →
    Subpower I (M.chartCost ∘ Z) u → V.ComparedMarkings z I u Z

variable {V z I u Z}

theorem ComparedMarkings.detected (h : V.ComparedMarkings z I u Z)
    (hu : Tendsto u (I : Filter ℕ) atTop) : V.DetectedMarkings z I u Z := by
  obtain ⟨s,Γ,g,τ,hc,hm⟩ := h
  letI := g
  have hd := hm.clog_detection hu
  have ht := (clog_bounds hu).mono fun _ hi => hi.1
  obtain ⟨F,J,_,ho⟩ := coefficient_basis_of_detection hu ht hd
  refine ⟨s,Γ,g,τ,fun i => Nat.clog 2 (u i),ht,?_,hd⟩
  filter_upwards [ho,hc] with i hi hi'
  exact hi'.agree (s i).polarized hi

theorem HasHeightComparison.detection (h : V.HasHeightComparison) : V.HasHeightDetection := by
  obtain ⟨z,h⟩ := h
  exact ⟨z,fun I u Z hi hu hz hc => (h I u Z hi hu hz hc).detected hu⟩

theorem HasHeightComparison.polynomial (h : V.HasHeightComparison) (hs : M.Smooth) :
    ∃ N : ℕ, ∀ Z : Subvariety X, Chow.DefinedOverAlgebraics M.chow (Z : Set X) →
      V.intrinsicHeight Z ≤ (2 + M.chartCost Z)^N := h.detection.polynomial hs

end
end ZilberPink.Coordinates.Variation
