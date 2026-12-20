import ZilberPink.PointRealizationElliptic
import ZilberPink.EllipticFactorReduction
import ZilberPink.AffineArithmeticConclusion

/-!
# Reducing pointwise elliptic decompositions to arithmetic powers

The number of elliptic factors, their periods and their rational
quotient maps may vary with the point. In particular the source
of a finite tuple of upper half-plane systems may be complex.
-/

namespace ZilberPink.Legendre.Factors

open Coordinates
noncomputable section

variable {A : ModelObj} {V : WeightedVariation A.M 1}

/-- Only the filtration of the point Lie algebra must be detected.
No marked factors are required on a neighborhood. -/
def PointDecomposable (V : WeightedVariation A.M 1) : Prop :=
  ∀ x, ∃ (d : ℕ) (s : Fin d → ℂ), Nonempty (Decomposition V.V.label (V.V.H x x) s)

theorem Parameters.pointDecomposable {I : Type} [Finite I] {u : A.X → I → ℂ}
    (P : Parameters V u) : PointDecomposable V := by
  letI := Fintype.ofFinite I
  let e := (Fintype.equivFin I).symm
  exact fun x => ⟨_,periods (u x) ∘ e,⟨(P.factors x).reindex e e.surjective (fun _ => rfl)⟩⟩

theorem pointDecomposable_system {d : ℕ} (U : Fin d → UpperCharts A.M) : PointDecomposable (system U) :=
  fun x => ⟨d,_,⟨decomposition U x⟩⟩

theorem PointDecomposable.finiteOptima (h : PointDecomposable V) (hp : line.OrdinaryPowerFinite standard) :
    V.V.FiniteOptima := by
  apply V.finiteOptima_of_countable_matches (ModelObj.origin.power line) (ModelObj.origin.joint line standard)
    ((line.ordinaryPowerFinite_iff_complex standard stable_line).mp hp)
  intro x
  obtain ⟨d,s,⟨P⟩⟩ := h x
  exact ⟨d,Decomposition.exists_orbitMatch P⟩

def PointEllipticFinite : Prop :=
  ∀ (A : ModelObj) (V : WeightedVariation A.M 1), PointDecomposable V → V.V.FiniteOptima

theorem pointEllipticFinite_iff_line : PointEllipticFinite ↔ line.OrdinaryPowerFinite standard := by
  refine ⟨fun h => regularParametersFinite_iff_line.mp ?_,fun h A V hv => hv.finiteOptima h⟩
  exact fun A _ _ V _ _ P => h A V P.pointDecomposable

theorem pointEllipticFinite_iff_regular : PointEllipticFinite ↔ RegularParametersFinite :=
  pointEllipticFinite_iff_line.trans regularParametersFinite_iff_line.symm

theorem pointEllipticFinite_of_rational (h : RationalWholeTest) : PointEllipticFinite := by
  apply pointEllipticFinite_iff_line.mpr
  apply (line.ordinaryPowerFinite_iff_complex standard stable_line).mpr
  exact fun i => h.finiteOptima _ (ModelObj.origin.power_stable line ModelObj.origin_stable stable_line i) _

end
end ZilberPink.Legendre.Factors
