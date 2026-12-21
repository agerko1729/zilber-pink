import ZilberPink.BKUDualEquation
import ZilberPink.BKUMatchPolynomial
import ZilberPink.RationalPowerTraces

/-!
# Finiteness of dominant orbit drops on two punctured lines

The local rigidity estimate is applied to the two moving adjoints.
Only the second adjoint needs orbit dimension at least two.
-/

namespace ZilberPink.Coordinates.Variation
open AffineLine PlaneVariation Set Filter
open scoped Topology
noncomputable section

variable {P Q : Finset ℂ} {r s : ℕ} (V : Variation (model P) r) (W : Variation (model Q) s)
    (hw : W.weight = V.weight) {x : Space P} {y : Space Q}
    (D : V.MonodromySplit (smooth P) x) (E : W.MonodromySplit (smooth Q) y)

include D in
theorem dual_finite
    (hi : NoProperRationalIdeal (lieSpace (V.rational_algebraicMonodromy x)))
    (hj : NoProperRationalIdeal (lieSpace (W.rational_algebraicMonodromy y)))
    (hd : 2 ≤ E.moving.variation.data.a (whole (Space Q))) :
    {Y : Subvariety ((model P).Product (model Q)) |
      ((model P).regular_fst (model Q)).imageClosure Y = whole (Space P) ∧
      ((model P).regular_snd (model Q)).imageClosure Y = whole (Space Q) ∧
      (V.productSum W hw).data.a Y < (V.productSum W hw).data.a (whole _)}.Finite := by
  obtain ⟨q,hq,he⟩ := CurveMatch.exists_polynomial D.moving.variation E.moving.variation y E.fullLie hd
  exact V.dual_finite_of_equation W hw D E hi hj q hq (fun u v g T ha h₀ _ => he u v g T ha h₀)

theorem dual_finite_full (x : Space P) (y : Space Q)
    (hi : NoProperRationalIdeal (lieSpace (V.rational_algebraicMonodromy x)))
    (hj : NoProperRationalIdeal (lieSpace (W.rational_algebraicMonodromy y)))
    (hf : W.FullMonodromyLie (smooth Q) y) (hd : 2 ≤ W.data.a (whole (Space Q))) :
    {Y : Subvariety ((model P).Product (model Q)) |
      ((model P).regular_fst (model Q)).imageClosure Y = whole (Space P) ∧
      ((model P).regular_snd (model Q)).imageClosure Y = whole (Space Q) ∧
      (V.productSum W hw).data.a Y < (V.productSum W hw).data.a (whole _)}.Finite := by
  obtain ⟨D⟩ := V.exists_monodromySplit_smooth (smooth P) x
  obtain ⟨E⟩ := W.exists_monodromySplit_smooth (smooth Q) y
  apply V.dual_finite W hw D E hi hj
  rwa [hf.moving_orbit E]

end
end ZilberPink.Coordinates.Variation
