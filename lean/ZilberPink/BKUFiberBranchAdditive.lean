import ZilberPink.BKUFiberBranchMoving
import ZilberPink.BKUFiberBranch
import ZilberPink.ABABlock
import ZilberPink.PairDropList

/-!
# Adding a frozen summand to a moving variation

If monodromy contributes the full orbit rank, the generic
rank increases by the entire rank of the frozen summand.
The statement does not assert such independence at each point.
-/

namespace ZilberPink.Coordinates.Variation

open Set HodgeSum
noncomputable section
variable {A B : ModelObj} {r s : ℕ} (V : Variation B.M r) (C : Variation B.M s) (hw : C.weight = V.weight)

theorem directSum_rank_comm (Y : Subvariety B.X) :
    (C.directSum V hw).data.a Y = (V.directSum C hw.symm).data.a Y := by
  have hh (U W : WeightedVariation B.M V.weight) : (W.plus U).V.data.a Y ≤ (U.plus W).V.data.a Y :=
    (WeightedVariation.representation_pair (MovingField.right U W) (MovingField.left U W)).orbit_le Y
  let T : WeightedVariation B.M V.weight := ⟨s,C,hw⟩
  exact (hh V.asWeighted T).antisymm (hh T V.asWeighted)

theorem directSum_additive_of_orbitFromMonodromy (h : V.OrbitFromMonodromy)
    (hc : ∀ x (γ : Path (B.M.point x) (B.M.point x)), (C.transportChange γ).l = 1) :
    (C.directSum V hw).data.a (whole B.X) = C.data.a (whole B.X) + V.data.a (whole B.X) := by
  let W := C.directSum V hw
  obtain ⟨x,hx,hm⟩ := (W.domain_isGreatest (whole B.X)).1
  have hl := (C.directSum_quotient_left V hw).max_of_max B.smooth hx hm
  have hg := W.genericGroup_eq_of_max B.smooth (W.group_of_max_orbit_smooth B.smooth hx hm)
  have hk : lieSpace (V.rational_algebraicMonodromy x) ≤ C.rightAxis V hw x := by
    intro T ht
    apply (C.mem_rightAxis V hw x T).mpr
    change block 0 T ∈ lie (W.markedGroup x x)
    rw [←hg]
    apply W.lie_algebraicMonodromy_le B.smooth x
    exact directSum_monodromy_block C hw x (hc x) ht
  have hh : V.monodromyOrbitRank x ≤ W.pointOrbitRank x - C.pointOrbitRank x :=
    (Filtered.rank_mono _ hk).trans_eq (C.directSum_point_increment V hw x).symm
  rw [hm,hl,h.at_point x] at hh
  exact le_antisymm (C.directSum_domain_le V hw _) (le_sub_iff_add_le'.mp hh)

variable (W : Variation A.M s) (he : W.weight = V.weight)

theorem frozen_sum_rank (h : V.OrbitFromMonodromy) (u : A.X) :
    ((W.pullback (B.M.regular_const A.M u)).directSum V he).data.a (whole B.X) =
      W.pointOrbitRank u + V.data.a (whole B.X) := by
  let f := B.M.regular_const A.M u
  let C := W.pullback f
  have ht (x : B.X) (γ : Path (B.M.point x) (B.M.point x)) : (C.transportChange γ).l = 1 := by
    have hh : f.onPath γ = Path.refl (A.M.point u) := by apply Path.ext; rfl
    rw [show C.transportChange γ = W.transportChange (f.onPath γ) from W.pullback_transportChange f γ,
      hh,W.transportChange_refl_l]
  obtain ⟨x,_,hx⟩ := (C.domain_isGreatest (whole B.X)).1
  have hC : C.data.a (whole B.X) = W.pointOrbitRank u := hx.symm
  exact (V.directSum_additive_of_orbitFromMonodromy C he h ht).trans (congrArg (· + _) hC)

end
end ZilberPink.Coordinates.Variation
