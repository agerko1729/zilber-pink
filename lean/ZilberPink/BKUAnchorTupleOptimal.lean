import ZilberPink.BKUAnchorProductOptimal
import ZilberPink.BKUAnchorChoose

/-!
# The tuple of optimal points is a complex optimum on the power
-/

namespace ZilberPink.Coordinates.RelativeExcess

open Function Set Filter
open scoped Topology
noncomputable section

open ProjectiveModel OwnEnvelope

open ModelObj WeightedVariation
variable {B : ModelObj} {w : ℤ} (hb : B.M.StableOverAlgebraics) (W : WeightedVariation B.M w)

theorem optimal_tuple {l : List B.X} (hl : ∀ x ∈ l, x ∈ points W) :
    ZilberPink.point (tuple l) ∈ optima (origin.joint B W l.length).V.data.e univ := by
  induction l with
  | nil =>
    refine ⟨mem_univ _,fun Y _ hlt => ?_⟩
    exact (hlt.not_ge (fun z _ => Subsingleton.elim (α:=origin.X) z (tuple (B:=B) []))).elim
  | cons x l ih =>
    let A := origin.power B l.length
    let U := origin.joint B W l.length
    let T := U.V.productSum W.V (W.weight.trans U.weight.symm)
    change ZilberPink.point (tuple (x :: l)) ∈ optima (origin.joint B W (l.length+1)).V.data.e univ
    rw [origin.joint_succ]
    have ht := ih (fun z hz => hl z (List.mem_cons_of_mem x hz))
    have hx := hl x (List.mem_cons_self ..)
    exact fiber_optimum_of_optimum (A:=A.product B) (B:=A) (W:=T) (V:=U.V) (A.M.regular_fst B.M)
      (Variation.directSum_quotient_right ..).representation ht
      (slice_optimum (A:=A) (B:=B) (V:=W.V) (W:=T)
        (Variation.directSum_quotient_left ..).representation (tuple l) hx)

/-- On optimal points, zero joint excess forces the tuple itself
to be defined over the algebraic numbers. -/
theorem value_zero_iff {l : List B.X} (hl : ∀ x ∈ l, x ∈ points W) :
    value hb W l = 0 ↔ Chow.DefinedOverAlgebraics (origin.power B l.length).M.chow {tuple l} := by
  constructor
  · intro he
    let A := origin.power B l.length
    let ha := origin.power_stable B origin_stable hb l.length
    let U := origin.joint B W l.length
    let z := tuple l
    by_contra hn
    have hn' : ha.envelope (ZilberPink.point z) ≠ ZilberPink.point z :=
      fun h => hn ((ha.envelope_eq_iff _).mp h)
    have ht := (optimal_tuple W hl).2 _ (mem_univ _) (lt_of_le_of_ne (ha.le_envelope _) hn'.symm)
    change U.V.data.e (ZilberPink.point z) < U.V.data.e (ha.envelope (ZilberPink.point z)) at ht
    rw [U.V.source_defect_point] at ht
    change U.V.data.e (ha.envelope (ZilberPink.point z)) - U.V.pointOrbitRank z = 0 at he
    omega
  exact fun h => excess_of_defined _ _ h

end
end ZilberPink.Coordinates.RelativeExcess
