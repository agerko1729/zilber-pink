import ZilberPink.BKUAnchorSlicePoint
import ZilberPink.BKUAnchorMinimum
import ZilberPink.PairProjectorRational

/-!
# Only finitely many optimal points can be appended without increasing the excess
-/

namespace ZilberPink.Coordinates.RelativeExcess

open Function Set Filter
open scoped Topology
noncomputable section

open ProjectiveModel OwnEnvelope

variable {A B : ModelObj} {r s m : ℕ} (ha : A.M.StableOverAlgebraics) (hb : B.M.StableOverAlgebraics)
    {U : Variation A.M r} {V : Variation B.M s} {W : Variation (A.product B).M m}
    (hu : W.LocalHodgeRepresentation (U.pullback (A.M.regular_fst B.M)))
    (hv : W.LocalHodgeRepresentation (V.pullback (A.M.regular_snd B.M)))
    (t : A.X) {x : B.X}

local instance : T1Space (A.M.Product B.M) := (A.M.segre B.M).t1

include hu hv in
theorem append_lower (hx : ZilberPink.point x ∈ optima V.data.e univ) :
    excess ha U t ≤ excess (B:=A.product B) (A.M.stableOverAlgebraics_segre B.M ha hb) W ⟨t,x⟩ := by
  have ht := lower_bound (A:=A.product B) (A.M.stableOverAlgebraics_segre B.M ha hb) ha
    (A.M.regular_fst B.M) (fun σ z => congrArg Product.fst (A.M.act_segre B.M ha hb σ z))
    hu (A.product B).M.definedOverAlgebraics_univ (slice_optimum (A:=A) (B:=B) hv t hx)
  exact ht.trans_eq (congrArg (fun u => W.data.e ((A.M.stableOverAlgebraics_segre B.M ha hb).envelope
    (ZilberPink.point (⟨t,x⟩ : (A.product B).X))) - u) (W.source_defect_point _))

include hu hv in
theorem finite_append (hh : CMSweep.ArithmeticCompetitors (S:=A.product B) W) :
    {x : B.X | ZilberPink.point x ∈ optima V.data.e univ ∧
      excess (B:=A.product B) (A.M.stableOverAlgebraics_segre B.M ha hb) W ⟨t,x⟩ ≤ excess ha U t}.Finite := by
  let g := A.M.regular_fst B.M
  have hp := hh _ (isClosed_univ.inter ((ha.envelope (ZilberPink.point t)).isClosed.preimage g.continuous))
  have ht := finite_minimum (A:=A.product B) (A.M.stableOverAlgebraics_segre B.M ha hb) ha g
    (fun σ z => congrArg Product.fst (A.M.act_segre B.M ha hb σ z))
    hu (A.product B).M.definedOverAlgebraics_univ hp
  let j : B.X → Subvariety (A.product B).X := fun x => ZilberPink.point ⟨t,x⟩
  have hi : Injective j := by
    intro x y he
    have hx : (⟨t,x⟩ : (A.product B).X) ∈ (j y : Set (A.product B).X) := he ▸ mem_singleton _
    exact congrArg Product.snd (show (⟨t,x⟩ : (A.product B).X) = ⟨t,y⟩ from hx)
  refine (ht.preimage hi.injOn).subset ?_
  rintro x ⟨hx,hle⟩
  refine ⟨slice_optimum (A:=A) (B:=B) hv t hx,?_⟩
  change W.data.e _ - W.data.e (ZilberPink.point (⟨t,x⟩ : (A.product B).X)) ≤ _
  rwa [W.source_defect_point]

end
end ZilberPink.Coordinates.RelativeExcess
