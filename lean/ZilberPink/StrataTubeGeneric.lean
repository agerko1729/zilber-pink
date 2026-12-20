import ZilberPink.StrataTubePower

/-!
# A generic coefficient-field orbit estimate allowing arbitrary fixed factors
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

open AffinePrincipal ModelObj
variable {a : Vec k} {p : PrimeChart.Pol d} (hp : p ≠ 0) (ha : ∀ i, p.coeff i ∈ generated a)

include ha in
/-- Uniform in the choice of equation with coefficients in the generated field.
The open set in the conclusion can depend on the variation. -/
theorem bound_of_generated (h : a ∉ exceptionalCoefficients k) (ht : RationalPointTest)
    {r : ℕ} (V : Variation (AffinePrincipal.obj p hp).M r) : V.OpenOrbitBound := by
  let B := AffinePrincipal.obj p hp
  let x := Classical.arbitrary B.X
  obtain ⟨E⟩ := V.exists_monodromySplit_smooth B.smooth x
  let W := E.moving.weighted
  let C := E.fixed.weighted
  let m := (C.V.pointOrbitRank x).toNat + 1
  have hm : C.V.pointOrbitRank x < m := by unfold m; omega
  let y := Classical.arbitrary (origin.power B m).X
  have hh := full_bound_of_iso (powerPolynomial_ne_zero p hp m) (power_generated ha m)
    h ht (powerIso p hp m).symm (origin.joint B W m) (origin.joint_fullMonodromyLie B W E.fullLie m y)
  have hj := W.openOrbitBound_fixed_of_power C x E.zero hm hh
  exact hj.shift (c := 0) (fun Y => by rw [add_zero];exact (E.orbit Y).symm)


end TubeModel
end
end ZilberPink.Coordinates
