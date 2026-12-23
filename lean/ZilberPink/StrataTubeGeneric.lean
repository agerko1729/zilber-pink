import ZilberPink.StrataTubeConclusion

/-!
# A generic coefficient-field orbit estimate allowing arbitrary fixed factors
-/

/-!
## Products and changes of base in the coefficient-field bound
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

open AffinePrincipal MvPolynomial
variable {a : Vec k} {p : PrimeChart.Pol d} (hp : p ≠ 0) (ha : ∀ i, p.coeff i ∈ generated a)

include ha in
theorem power_generated (m : ℕ) (i) : (powerPolynomial p m).coeff i ∈ generated a := by
  let F := algebraicClosure (tupleField a) ℂ
  let s := algebraMap F ℂ
  have he : ∃ b : MvPolynomial (Fin d) F, MvPolynomial.map s b = p := by
    apply mem_range_map_iff_coeffs_subset.mpr
    intro x hx
    obtain ⟨j,_,rfl⟩ := mem_coeffs_iff.mp hx
    exact ⟨⟨_,mem_algebraicClosure_iff.mpr ((mem_generated_field _ _).mp (ha _))⟩,rfl⟩
  obtain ⟨b,hb⟩ := he
  have hm (t : ℕ) : ∃ c : MvPolynomial (Fin (d*t)) F, MvPolynomial.map s c = powerPolynomial p t := by
    induction t with
    | zero => exact ⟨1,map_one _⟩
    | succ t ih =>
      obtain ⟨c,hc⟩ := ih
      refine ⟨rename (Fin.castAdd d) c * rename (Fin.natAdd (d*t)) b,?_⟩
      rw [_root_.map_mul,map_rename,map_rename,hc,hb]
      rfl
  obtain ⟨c,hc⟩ := hm m
  rw [← hc,coeff_map]
  exact (mem_generated_field a _).mpr (mem_algebraicClosure_iff.mp (c.coeff i).property)

include ha in
theorem full_bound_of_iso (h : a ∉ exceptionalCoefficients k) (ht : RationalPointTest)
    {B : ModelObj} (F : ModelObj.RegularIso (AffinePrincipal.obj p hp) B)
    (V : WeightedVariation B.M 0) {z : B.X} (hv : V.V.FullMonodromyLie B.smooth z) :
    V.V.OpenOrbitBound := by
  apply F.openOrbitBound
  let W := WeightedVariation.pullback F.regular V
  let y := F.map.symm z
  have hh : W.V.FullMonodromyLie (AffinePrincipal.obj p hp).smooth y :=
    (V.V.pullback_fullMonodromyLie_iff_of_dense F.regular F.map.surjective.denseRange y).mpr (hv.at_point _)
  cases d with
  | zero =>
    have hb := W.V.period_le_sdim (whole (AffinePrincipal.obj p hp).X)
    have hz : 0 ≤ W.V.data.p (whole (AffinePrincipal.obj p hp).X) := Int.natCast_nonneg _
    rw [AffinePrincipal.dimension] at hb
    have hu : W.V.data.p (whole (AffinePrincipal.obj p hp).X) = 0 := by omega
    exact Variation.openOrbitBound_small_or_full (Or.inr (Or.inl hu))
  | succ d => exact orbit_bound_of_coefficients hp ha W hh h ht


end TubeModel
end
end ZilberPink.Coordinates

/-! ## The generic orbit estimate -/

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
