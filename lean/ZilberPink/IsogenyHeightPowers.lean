import ZilberPink.IsogenyHeightPoint
import ZilberPink.IsogenyHeightCriterion
import ZilberPink.PointSheetPowers
import ZilberPink.EllipticFactorReduction

/-!
# Arithmetic height of arbitrary elliptic tuples

The bound holds unconditionally if every non-CM rational match
is between equal j-values. The two-parameter determinant
condition supplies the height test on each external power.
-/

namespace ZilberPink.Legendre.IsogenyHeight

open Coordinates CM
noncomputable section
open Factors
variable {X : Type} [TopologicalSpace X] {n d : ℕ} {M : ProjectiveModel X n} {I J : Type}
    {V : WeightedVariation M 1} {u : X → I → ℂ}
open Set ModelObj
variable [Finite I] [IrreducibleSpace X]

theorem Presentation.height_of_matches (h : Presentation V u) (hc : Costs M u) {S : Set X} {k : ℕ}
    (hm : ∀ x ∈ S, Chow.DefinedOverAlgebraics M.chow {x} → SmallMatches (u x) (pointBudget M x^k)) :
    V.V.ArithmeticPointHeightBound S := by
  obtain ⟨N,hN,he⟩ := hc.control h.1 k
  exact h.point_height ⟨N,hN,fun x hx hA => he x hA (hm x hx hA)⟩

theorem Presentation.height_bounded_matches (h : Presentation V u) (hc : Costs M u) (b : ℕ) :
    V.V.ArithmeticPointHeightBound {x | SmallMatches (u x) b} :=
  h.height_of_matches hc (k:=b) fun x hx _ =>
    hx.mono (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (two_le_pointBudget _ x) b))

theorem Presentation.height_separate (h : Presentation V u) (hc : Costs M u) :
    V.V.ArithmeticPointHeightBound {x | Separate (u x)} :=
  h.height_of_matches hc (k:=0) (fun x hx _ => hx.smallMatches (h.1 x))

theorem Presentation.height (h : Presentation V u) (hc : Costs M u) (hb : DeterminantBound) (S : Set X) :
    V.V.ArithmeticPointHeightBound S := by
  obtain ⟨k,hk⟩ := hb.smallMatches hc h.1
  exact h.height_of_matches hc (fun x _ => hk x)

variable (D : ModelObj) (hD : D.M.StableOverAlgebraics) (k : ℕ)
include hD

theorem standard_power_separate :
    (D.joint line standard k).V.ArithmeticPointHeightBound {x | Separate (external D line (values axis) k x)} :=
  (presentation_standard.power D line k).height_separate (costs_standard.power D line hD stable_line k)

theorem standard_power_height (h : DeterminantBound) (S : Set (D.power line k).X) :
    (D.joint line standard k).V.ArithmeticPointHeightBound S :=
  (presentation_standard.power D line k).height (costs_standard.power D line hD stable_line k) h S

open PeriodSquare in
theorem square_power_separate :
    (D.joint plane weightedPair k).V.ArithmeticPointHeightBound {x | Separate (external D plane coords k x)} :=
  (presentation_square.power D plane k).height_separate (costs_square.power D plane hD stable_plane k)

open PeriodSquare in
theorem square_power_height (h : DeterminantBound) (S : Set (D.power plane k).X) :
    (D.joint plane weightedPair k).V.ArithmeticPointHeightBound S :=
  (presentation_square.power D plane k).height (costs_square.power D plane hD stable_plane k) h S

omit hD

theorem DeterminantBound.regularParametersFinite (h : DeterminantBound)
    (hj : ∀ k, let S := origin.power line k
      let W := (origin.joint line standard k).V
      ∀ A, Chow.DefinedOverAlgebraics S.M.chow A → W.HasDropJetPatches A ∧ S.EscapeTest W A W.HasSectorJets) :
    RegularParametersFinite := by
  have ht : line.PointWitnessJetPowers standard := by
    apply pointWitnessJetPowers_of_heights stable_line
    intro i S W A hA
    obtain ⟨ha,he⟩ := hj i A hA
    exact ⟨ha,standard_power_height origin origin_stable i h A,he⟩
  exact regularParametersFinite_iff_line.mpr ((ht.dropJetPowers stable_line).finite stable_line)

end
end ZilberPink.Legendre.IsogenyHeight
