import ZilberPink.HodgeClasses.Components
import ZilberPink.HodgeTensors.Members
import ZilberPink.PureVariations.Sections

/-!
# Zilber–Pink for classical polarizable integral variations

The input consists of a classical variety and a filtered lattice. At
a reference point specify the level by its action on the complexified
stalk. If a marked presentation at that level meets the hypotheses
of the proper-map conjecture, all presentations give the same family.
No conjecture is assumed in this comparison.
-/

namespace ZilberPink.Coordinates.PureVariations

open Function Set Filter TopologicalSpace CategoryTheory Opposite LatticeSheaf
open scoped Topology TensorProduct
noncomputable section

variable {S : ClassicalBase} {r s : ℕ} {z : S.X}
  {Γ : Subgroup (RationalChange r)} {C : Set (Subvariety S.X)}

namespace Framed

private theorem action_transport {T U : PlotSpace} (L : Framed T r) (h : T = U)
    (x : T.space) (y : U.space) (he : HEq x y) (Γ : Subgroup (RationalChange r)) :
    HEq (L.action x Γ) ((L.transport h).action y Γ) := by
  cases h
  cases he
  rfl

private theorem data_transport {T U : PlotSpace} (L : Framed T r) (K : Framed T s)
    (h : T = U) (he : L.D = K.D) : (L.transport h).D = (K.transport h).D := by
  cases h
  exact he

/-- Keep the same matrices and the same stalk marking, and change
the projective embedding. -/
theorem change_embedding (L : Framed S.plotSpace r) (P Q : S.Presentation)
    (h : ProperFamily Q.obj (L.realize Q).atlas z Γ C) :
    ProperFamily P.obj (L.realize P).atlas z Γ C := by
  obtain ⟨hg, hi, hf, hn, hp, he⟩ := h
  rw [L.realize_pullback P Q]
  let V := (L.realize Q).atlas
  refine ⟨le_trans (V.pullback_monodromyGroup_le (P.iso Q).regular z) hg,
    ?_, ?_, hn, (P.proper_iff Q V hg).mpr hp, (P.atypical_eq Q V hg).trans he⟩
  · exact hi.trans ((P.iso Q).integralIdentityGroup_eq V z).symm.le
  exact fun hn' => hf ((congrArg Γ.relIndex ((P.iso Q).integralGenericGroup_eq V z).symm).trans hn')

/-- Changing both the embedding and the frames preserves all hypotheses,
the action of the level on the reference stalk, and the entire family. -/
theorem change_choices (L : Framed S.plotSpace r) (K : Framed S.plotSpace s)
    (he : L.D = K.D) (P Q : S.Presentation)
    (h : ProperFamily Q.obj (L.realize Q).atlas z Γ C) :
    ∃ Δ, HEq (L.action (S.point z) Γ) (K.action (S.point z) Δ) ∧
      ProperFamily P.obj (K.realize P).atlas z Δ C := by
  have h' := L.change_embedding P Q h
  obtain ⟨Δ, hk, hc⟩ := transfer_family (B := P.obj) (L.transport P.plotSpace_eq)
    (K.transport P.plotSpace_eq) (L.data_transport K P.plotSpace_eq he) h'
  have he' : HEq (S.point z) (P.M.point z) := HEq.rfl
  exact ⟨Δ, ((L.action_transport P.plotSpace_eq _ _ he' Γ).trans hk).trans
    (K.action_transport P.plotSpace_eq _ _ he' Δ).symm, hc⟩

end Framed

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

/-- One may use any one marked realization of the filtered lattice. -/
theorem hasFamily_iff (L : Framed S.plotSpace r) (P : S.Presentation)
    (z : S.X) (A : StalkActions L.D z) (C : Set (Subvariety S.X)) :
    HasFamily L.D z A C ↔ ∃ Γ, L.action (S.point z) Γ = A ∧
      ProperFamily P.obj (L.realize P).atlas z Γ C := by
  constructor
  · rintro ⟨s, K, Q, Δ, he, ha, hc⟩
    obtain ⟨Γ, hg, h⟩ := K.change_choices L he P Q hc
    exact ⟨Γ, eq_of_heq (hg.symm.trans ha), h⟩
  rintro ⟨Γ, ha, h⟩
  exact ⟨r, L, P, Γ, rfl, heq_of_eq ha, h⟩

theorem hasFamily_action_iff (L : Framed S.plotSpace r) (P : S.Presentation)
    (z : S.X) (Γ : Subgroup (RationalChange r)) (C : Set (Subvariety S.X)) :
    HasFamily L.D z (L.action (S.point z) Γ) C ↔ ProperFamily P.obj (L.realize P).atlas z Γ C := by
  rw [hasFamily_iff L P]
  constructor
  · rintro ⟨Δ, he, hf⟩
    rwa [L.action_injective _ he] at hf
  exact fun h => ⟨Γ, rfl, h⟩

theorem HasFamily.unique {D : FilteredLattice S.plotSpace} {A : StalkActions D z}
    {C' : Set (Subvariety S.X)} (h : HasFamily D z A C) (h' : HasFamily D z A C') : C = C' := by
  obtain ⟨r, L, P, Γ, rfl, he, hg, _, _, _, _, hc⟩ := h
  rw [← eq_of_heq he, hasFamily_action_iff L P] at h'
  obtain ⟨_, _, _, _, _, hc'⟩ := h'
  exact hc.symm.trans hc'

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
    refine (hasFamily_action_iff L P z Γ _).mpr ?_
    change L.realize P = E at hL
    rw [hL]
    exact ⟨hg, hi, hf, hn, hp, rfl⟩
  rintro h S D _ z A C ⟨r, L, P, Γ, _, _, hg, hi, hf, hn, hp, rfl⟩
  exact h P.obj r (L.realize P) z Γ hg hi hf hn hp

/-- One open arithmetic bound suffices for the unmarked problem.
Conversely finiteness gives that bound by taking singletons. -/
theorem conjecture_iff_fourth_orbits : Conjecture ↔
    ∀ (B : ModelObj) (W : WeightedVariation B.M 0) (z : B.X), ArithmeticSamples.Moving W z →
      (∀ y, ∀ e ∈ W.V.monodromyGroup y, e.Principal 4) → BKU.OnlyPointDrops W.V →
      HodgeTensors.FourthOrbitBound W.V z :=
  conjecture_iff_bku.trans BKU.conjecture_iff_fourth_orbits

/-- Universal finiteness gives the closed proper locus also at the
library's wider arithmetic levels. The family is computed anew at each level. -/
theorem Conjecture.locus (h : Conjecture) (L : Framed S.plotSpace r) (P : S.Presentation)
    (hg : (L.realize P).atlas.monodromyGroup z ≤ Γ)
    (hl : (L.realize P).atlas.ArithmeticLevel P.obj.smooth z Γ)
    (hp : IsProperMap ((L.realize P).atlas.hodgePeriodMap hg P.obj.smooth)) :
    FiniteLocus (BKU.atypical (L.realize P).atlas hg) ∧
      ZilberPink.locus (BKU.atypical (L.realize P).atlas hg) ≠ univ :=
  (conjecture_iff_bku.mp h).locus P.obj (L.realize P) z Γ hg hl hp

open HodgeClasses DomainQuotient in
/-- The family can be tested using simultaneous rational Hodge classes,
orbit and period-image dimensions, and the singularity clause. -/
theorem mem_family (L : Framed S.plotSpace r) (P : S.Presentation)
    (h : HasFamily L.D z (L.action (S.point z) Γ) C)
    (hg : (L.realize P).atlas.monodromyGroup z ≤ Γ) (Y : Subvariety S.X) :
    let V := (L.realize P).atlas
    Y ∈ C ↔
      (∃ c : Finset (Mixed r), (∀ x ∈ c, x.InFormat V.weight V.label) ∧
        Y ∈ maximalMembers (inside (hodgeLocus (B := P.obj) V z (↑c)))) ∧
      (V.data.a (whole S.X) - V.data.a Y > V.data.p (whole S.X) - V.data.p Y ∨
        ∀ t ∈ V.domainPeriodImage hg (V.hodgeDomain z) Y,
          ¬ ∃ k, Regular (V.domainPeriodImage hg (V.hodgeDomain z) (whole S.X)) t k) := by
  obtain ⟨_, hi, hf, _, hp, he⟩ := (hasFamily_action_iff L P z Γ C).mp h
  rw [← he]
  exact atypical_iff_hodgeComponent (B := P.obj) (L.realize P).atlas z hg
    ((L.realize P).atlas.arithmeticLevel_of_connected P.obj.smooth z hi hf).domain hp Y

/-- Finiteness for every proper map at an admissible arithmetic level,
with the union proper and Zariski closed, is equivalent to the conjecture. -/
theorem conjecture_iff_proper_levels : Conjecture ↔
    ∀ (S : ClassicalBase) (r : ℕ) (L : Framed S.plotSpace r) (P : S.Presentation)
      (z : S.X) (Γ : Subgroup (RationalChange r)) (hg : (L.realize P).atlas.monodromyGroup z ≤ Γ),
      (L.realize P).atlas.ArithmeticLevel P.obj.smooth z Γ →
      IsProperMap ((L.realize P).atlas.hodgePeriodMap hg P.obj.smooth) →
      FiniteLocus (BKU.atypical (L.realize P).atlas hg) ∧
        ZilberPink.locus (BKU.atypical (L.realize P).atlas hg) ≠ univ := by
  refine ⟨fun h _ _ L P _ _ hg hl hp => h.locus L P hg hl hp, ?_⟩
  rintro h S D _ z A C ⟨r, L, P, Γ, _, _, hg, hi, hf, _, hp, rfl⟩
  exact (h S r L P z Γ hg ((L.realize P).atlas.arithmeticLevel_of_connected P.obj.smooth z hi hf)
    hp).1.1

end
end ZilberPink.Coordinates.PureVariations
