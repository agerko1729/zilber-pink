import ZilberPink.BKUPathJets
import ZilberPink.BKUPathBits
import ZilberPink.BKUArithmeticRoute

/-!
# Arithmetic comparisons with preselected path markings

The choice of paths is made before the test input and samples.
The two formulations are equivalent as tests on optimal subvarieties.
-/

namespace ZilberPink.Coordinates.BKU

open Set AffinePrincipal
noncomputable section

/-- A single path marking is used for the fixed tensor format and
for the boundary jets. No growth bound on the metric is requested. -/
def ChosenComparisons : Prop :=
  ∀ (d : ℕ) (q : RationalPolynomial d) (hq : q ≠ 0),
    let B := obj (rationalMap d q) (rationalMap_ne hq)
    ∀ (r : ℕ) (V : Variation B.M r), V ∈ B.movingRepresentatives r →
      ∃ z : B.X, let γ := (exists_controlledPaths V z).choose
        ∀ A, Chow.DefinedOverAlgebraics B.M.chow A →
          ChosenPointBits V γ (A ∩ {x | V.pointOrbitRank x + 2 ≤ V.data.a (whole B.X)}) ∧
            V.HasDropJetPatches A ∧ ChosenEscapeTest V γ A

theorem rationalComparisons_iff_chosen : RationalComparisons ↔ ChosenComparisons := by
  constructor
  · intro h d q hq B r V hV
    let z : B.X := Classical.choice inferInstance
    refine ⟨z,?_⟩
    dsimp only
    intro A hA
    obtain ⟨hh,hj,he⟩ := h d q hq r V hV A hA
    have ha := rationalMap_algebraic q
    have hB : B.M.StableOverAlgebraics := stable _ ha _
    have hw := (B.movingRepresentatives_subset r hV).1
    have ht := (hh.witnesses hw B.smooth).of_orbit_drop hB hA
    have hγ := (exists_controlledPaths V z).choose_spec
    exact ⟨(hγ.shortPointBits_iff ha hw _).mp hh,hj,(hγ.motionEscapeTest_iff ha hA ht).mp he⟩
  · intro h d q hq B r V hV A hA
    obtain ⟨z,hz⟩ := h d q hq r V hV
    obtain ⟨hh,hj,he⟩ := hz A hA
    have ha := rationalMap_algebraic q
    have hγ := (exists_controlledPaths V z).choose_spec
    exact ⟨(hγ.shortPointBits_iff ha (B.movingRepresentatives_subset r hV).1 _).mpr hh,hj,
      hγ.motionEscapeTest ha he⟩

theorem of_chosen_comparisons (traces : TubeModel.IntegralConjugateTraces)
    (estimates : ChosenComparisons) : Conjecture :=
  of_rational_comparisons traces (rationalComparisons_iff_chosen.mpr estimates)

end
end ZilberPink.Coordinates.BKU
