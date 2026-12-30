import ZilberPink.BKUStatement
import ZilberPink.PureVariations.RegularGerms
import ZilberPink.PureVariations.FlatCoordinates

/-!
# The proper-map conjecture for a classical integral variation

The input is a smooth classical variety and a filtered lattice of
one pure weight. A level is specified by its action on one stalk.
The family is computed in a compatible marked presentation.

The conjecture is open. Here we prove equivalence with the
coordinate statement `BKU.Conjecture`. Independence of the
presentation and the arithmetic criterion are in
`ZilberPink.PureVariations.Conjecture`.
-/

namespace ZilberPink.Coordinates.PureVariations

open Function Set Filter TopologicalSpace CategoryTheory Opposite LatticeSheaf
open scoped Topology TensorProduct
noncomputable section

def ClassicalBase.plotSpace (S : ClassicalBase) : PlotSpace where
  space := S.analyticBase
  plot g := S.Plot (S.value ∘ g)

private def spaceOn (X : Type) (t : TopologicalSpace X)
    (L : ∀ {d : ℕ}, (Vec d → X) → Prop) : PlotSpace := ⟨@TopCat.of X t, @L⟩

variable {S : ClassicalBase} (P : S.Presentation)

theorem ClassicalBase.Presentation.plots_eq : @S.Plot = @P.M.Plot :=
  funext fun _ => funext fun g => propext (P.plot_iff g)

theorem ClassicalBase.Presentation.plotSpace_eq : S.plotSpace = modelSpace P.M :=
  congrArg₂ (spaceOn S.X) P.pointsTopology_eq P.plots_eq

variable {r : ℕ}

namespace Framed

def realize (L : Framed S.plotSpace r) (P : S.Presentation) : StalkVariation P.M r :=
  (L.transport P.plotSpace_eq).stalk P.obj.smooth

theorem realize_surjective (P : S.Presentation) :
    Surjective (fun L : Framed S.plotSpace r => L.realize P) := by
  intro E
  refine ⟨(framed E).transport P.plotSpace_eq.symm, ?_⟩
  simp only [realize, transport_back, stalk_framed]

end Framed

/-- The level contains monodromy, is neat, has finite index in the
integral generic group and lies in the real identity component.
The period map at this level is proper. -/
def ProperFamily (B : ModelObj) {r : ℕ} (V : Variation B.M r) (z : B.X)
    (Γ : Subgroup (RationalChange r)) (C : Set (Subvariety B.X)) : Prop :=
  ∃ hg : V.monodromyGroup z ≤ Γ,
    Γ ≤ V.integralIdentityGroup B.smooth z ∧ Γ.relIndex (V.integralGenericGroup B.smooth z) ≠ 0 ∧
    NeatLevel Γ ∧ IsProperMap (V.hodgePeriodMap hg B.smooth) ∧ BKU.atypical V hg = C

/-- Candidate levels specified as sets of transformations of the reference
fiber. Only actions of the prescribed arithmetic subgroups are admitted. -/
abbrev StalkActions (D : FilteredLattice S.plotSpace) (z : S.X) :=
  Set (ComplexStalk D.lattice.presheaf (S.point z) → ComplexStalk D.lattice.presheaf (S.point z))

/-- A family at the given level. The witnesses choose a presentation,
markings and a polarization. The comparison theorem eliminates these choices. -/
def HasFamily (D : FilteredLattice S.plotSpace) (z : S.X)
    (A : StalkActions D z) (C : Set (Subvariety S.X)) : Prop :=
  ∃ (r : ℕ) (L : Framed S.plotSpace r) (P : S.Presentation) (Γ : Subgroup (RationalChange r)),
    L.D = D ∧ HEq (L.action (S.point z) Γ) A ∧ ProperFamily P.obj (L.realize P).atlas z Γ C

/-- The Zilber–Pink conjecture with a proper period map, for one pure
weight on a smooth irreducible classical complex quasi-projective variety.
This proposition has no unconditional proof here. -/
def Conjecture : Prop :=
  ∀ (S : ClassicalBase) (D : FilteredLattice S.plotSpace), IsVariation D →
    ∀ (z : S.X) (A : StalkActions D z) (C : Set (Subvariety S.X)),
      HasFamily D z A C → (maximalMembers C).Finite

/-- The marked and unmarked problems are equivalent. -/
theorem conjecture_iff_bku : Conjecture ↔ BKU.Conjecture := by
  constructor
  · intro h B r E z Γ hg hi hf hn hp
    let P := ClassicalBase.modelPresentation B
    obtain ⟨L, hL⟩ := Framed.realize_surjective P E
    apply h (ClassicalBase.ofModel B) L.D L.valid z (L.action _ Γ) _
    refine ⟨r, L, P, Γ, rfl, HEq.rfl, ?_⟩
    change L.realize P = E at hL
    rw [hL]
    exact ⟨hg, hi, hf, hn, hp, rfl⟩
  rintro h S D _ z A C ⟨r, L, P, Γ, _, _, hg, hi, hf, hn, hp, rfl⟩
  exact h P.obj r (L.realize P) z Γ hg hi hf hn hp

end
end ZilberPink.Coordinates.PureVariations
