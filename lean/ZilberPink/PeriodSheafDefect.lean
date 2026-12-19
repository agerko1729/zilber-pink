import ZilberPink.PeriodImageSheaf
import ZilberPink.AmbientRegularity

/-!
# Computing both dimensions of the Hodge defect by analytic sheaf charts
-/

namespace ZilberPink.Coordinates.Variation

open Function Set Filter
open scoped Topology
noncomputable section

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T]
  {n m r : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel T m}
  {Γ : Subgroup (RationalChange r)}

variable [IrreducibleSpace X] {V : Variation M r} {x z : X}

open DomainQuotient TopologicalSpace

variable (V : Variation M r) (hs : M.Smooth) (hΓ : V.monodromyGroup z ≤ Γ) (hl : V.DomainLevel hs z Γ)

open ComplexGerms
open scoped Matrix.Norms.Elementwise

def orbitSlice (x : X) : Set (Mat r) :=
  flagSlice V.label (orbitFrames V.label (realIdentityGroup (V.markedGroup x x)) (V.H x x)) (V.H x x)

def OrbitCoordinates (x : X) (a : ℕ) : Prop :=
  ∃ b : V.orbitSlice x, b.val = 1 ∧ (AnalyticFunctions.ambient (V.orbitSlice x)).HasCoordinates b a

omit [IrreducibleSpace X] in
theorem orbitCoordinates_iff (x : X) (a : ℕ) : V.OrbitCoordinates x a ↔ V.RegularOrbit x a := by
  constructor
  · rintro ⟨b,hb,hr⟩
    have h := AnalyticFunctions.regularAt_iff_coordinates.mpr hr
    rwa [hb] at h
  intro h
  have hm : 1 ∈ V.orbitSlice x := by
    obtain ⟨ψ,_,_,_,he,hu,_⟩ := h
    exact he ▸ hu.self_of_nhds.1
  refine ⟨⟨1,hm⟩,rfl,AnalyticFunctions.regularAt_iff_coordinates.mp h⟩

/-- Only regular germs based at actual image points are used. -/
def SheafDefect (Y : Subvariety X) (δ : ℤ) : Prop :=
  ∃ x : X, V.GenericByPaths Y x ∧ ∃ (a p : ℕ), V.OrbitCoordinates x a ∧
    (∃ y : V.periodClosure hΓ Y, y.1 ∈ V.domainPeriodImage hΓ (V.hodgeDomain z) Y ∧
      (V.periodFunctions hs hΓ hl Y).HasCoordinates y p) ∧ δ = (a : ℤ) - p

theorem sheafDefect_iff (Y : Subvariety X) (δ : ℤ) :
    V.SheafDefect hs hΓ hl Y δ ↔ V.GeometricDefect hΓ Y δ := by
  constructor
  · rintro ⟨x,hx,a,p,ha,⟨y,hy,hp⟩,he⟩
    exact ⟨x,hx,a,p,(V.orbitCoordinates_iff x a).mp ha,⟨y.1,hy,
      (V.regular_iff_periodCoordinates hs hΓ hl Y y p).mpr hp⟩,he⟩
  rintro ⟨x,hx,a,p,ha,⟨y,hy,hp⟩,he⟩
  let b : V.periodClosure hΓ Y := ⟨y,subset_closure hy⟩
  exact ⟨x,hx,a,p,(V.orbitCoordinates_iff x a).mpr ha,⟨b,hy,
    (V.regular_iff_periodCoordinates hs hΓ hl Y b p).mp hp⟩,he⟩
end
end ZilberPink.Coordinates.Variation
