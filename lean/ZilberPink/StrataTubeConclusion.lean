import ZilberPink.StrataTubePoint
import ZilberPink.ArithmeticMatchBound
import ZilberPink.PointRealizationOpen

/-!
# One arithmetic target on a nonempty Zariski open for generic coefficient fields
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open Energy.Characters AffineLine TubeModel

open Fuchsian.Infinitesimal.Equations Fuchsian.Infinitesimal.Equations.Filtered.Exceptional
open LowerDimension
namespace TubeModel

variable {k n l q d : ℕ} {P : Finset ℂ} {w : ℂ} (D : Envelope P w)

open AffinePrincipal PathCover.QuadraticSlice
variable {p : PrimeChart.Pol (d+1)} (hp : p ≠ 0) {a : Vec k}
    (ha : ∀ i, p.coeff i ∈ generated a) (x : AffinePrincipal.region p)

variable (V : WeightedVariation (AffinePrincipal.obj p hp).M 0) {z : (AffinePrincipal.obj p hp).X}
    (hv : V.V.FullMonodromyLie (AffinePrincipal.obj p hp).smooth z)

include ha hv in
theorem nonmeagre_matches (h : a ∉ exceptionalCoefficients k) :
    ¬ IsMeagre ((AffinePrincipal.obj p hp).M.value ⁻¹' V.arithmeticFullMatches (A := AffinePrincipal.obj p hp)) := by
  let A := AffinePrincipal.obj p hp
  letI := A.M.locallyCompactSpace_points
  letI : Nonempty A.M.Points := Nonempty.map A.M.point inferInstance
  intro hn
  have he := hn.union (meagre_missing_matches hp ha V hv h)
  rw [preimage_compl,union_compl_self] at he
  exact not_isMeagre_of_isOpen isOpen_univ univ_nonempty he

include ha hv in
/-- The exceptional coefficient set depends only on the length of the tuple.
The auxiliary variation and Zariski open may depend on the source variation. -/
theorem fixed_target_of_coefficients (h : a ∉ exceptionalCoefficients k) :
    ∃ (B : ModelObj) (W : WeightedVariation B.M 0) (v : B.X),
      B.M.StableOverAlgebraics ∧ W.V.FullMonodromyLie B.smooth v ∧
        ∃ U : Set (AffinePrincipal.obj p hp).X, IsOpen U ∧ U.Nonempty ∧ U ⊆ V.matchedPoints W := by
  obtain ⟨B,W,v,hB,hW,hm⟩ := V.nonmeagre_arithmeticFullMatches_iff.mp (nonmeagre_matches hp ha V hv h)
  exact ⟨B,W,v,hB,hW,(V.nonmeagre_matches_iff_open W).mp hm⟩

include ha hv in
theorem orbit_bound_of_coefficients (h : a ∉ exceptionalCoefficients k) (ht : RationalPointTest) :
    V.V.OpenOrbitBound :=
  V.orbit_of_arithmeticFullMatches ht (nonmeagre_matches hp ha V hv h)


end TubeModel
end
end ZilberPink.Coordinates
