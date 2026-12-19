import ZilberPink.BelyiTransfer
import ZilberPink.BelyiLine
import ZilberPink.BelyiInclusion
import ZilberPink.InjectivePlotLift
import ZilberPink.EAClasses

/-!
# Testing the whole thrice-punctured sphere
-/

namespace ZilberPink.Coordinates

open Function Set
noncomputable section

/-- Finiteness of the optima of the whole twice-punctured affine
line for all integral polarized variations of weight zero. -/
def ThreePointOptima : Prop :=
  ∀ W : WeightedVariation (AffineLine.model {0,1}) 0, (optima W.V.data.e (inside univ)).Finite

namespace ThreePointOptima

abbrev base (P : Finset ℂ) : ModelObj :=
  { X := AffineLine.Space P, n := 2, M := AffineLine.model P, smooth := AffineLine.smooth P }

theorem finite_on_cover {A B : ModelObj} {f : A.X → B.X} (hf : A.M.RegularInCharts B.M f)
    (ho : Surjective f) (hh : ∀ x, (f ⁻¹' {x}).Finite) (hc : IsCoveringMap hf.onPoints)
    (h : ∀ W : WeightedVariation B.M 0, (optima W.V.data.e (inside univ)).Finite)
    {r : ℕ} (V : Variation A.M r) : (optima V.data.e (inside univ)).Finite := by
  obtain ⟨y⟩ := (inferInstance : Nonempty B.X)
  obtain ⟨q,⟨C⟩⟩ := hf.exists_directImageCharts hc (B.M.point y) (hh y)
  rw [← V.endomorphisms_defect]
  exact hf.finite_whole_of_induced hc.isOpenMap hh ho C V.endomorphisms (h ⟨_,C.push V.endomorphisms,rfl⟩)

theorem line (h : ThreePointOptima) {P : Finset ℂ} (hP : ∀ t ∈ P, IsAlgebraic ℚ t)
    {r : ℕ} (V : Variation (AffineLine.model P) r) : V.FiniteOptima := by
  obtain ⟨Q,hQ,_,⟨C⟩⟩ := AffineLine.exists_belyi_cover P hP
  let hf := AffineLine.inclusion_regular hQ
  apply ProjectiveModel.RegularInCharts.finiteOptima_of_cofinite_curve (A := base Q) (B := base P) hf
    (fun x => (finite_singleton x).preimage (AffineLine.inclusion_injective hQ).injOn) V
    (AffineLine.sdim_whole P).le (AffineLine.inclusion_cofinite hQ)
  exact finite_on_cover (A := base Q) (B := base {0,1}) C.regular C.onto C.finite C.cover h _

end ThreePointOptima
end
end ZilberPink.Coordinates
