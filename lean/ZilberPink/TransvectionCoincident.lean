import ZilberPink.PeriodFactorJoint
import ZilberPink.FFAxes

/-!
# Equal orbit ranks at rationally isomorphic fibers
-/

namespace ZilberPink.Coordinates.Variation

open Set HodgeSum
noncomputable section

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V W : Variation M r) (hw : V.weight = W.weight) (x : X)

theorem directSum_orbit_of_intertwines (e : RationalChange r)
    (he : ∀ t : ℂ, t ≠ 0 → e.l * torusOperator V.weight V.label (V.H x x) t =
      torusOperator V.weight W.label (W.H x x) t * e.l) :
    (V.directSum W hw).pointOrbitRank x = V.pointOrbitRank x := by
  let U := V.directSum W hw
  let L := projLeft r r
  let R := projRight r r
  let K := ((LinearMap.mulLeft ℂ e.l).comp L.l - (LinearMap.mulRight ℂ e.l).comp R.l).ker
  have hh : U.markedGroup x x ⊆ K := by
    intro T hT
    have hd := (U.polarized x x (U.covers x)).basis
    have hL := (V.directSum_compatible_left W hw (U.covers x)).respects_pointGroup hd hT
    have hR := (V.directSum_compatible_right W hw (U.covers x)).respects_pointGroup hd hT
    rw [eq_block_of_respects hL hR] at hT
    change e.l * L.l T - R.l T * e.l = 0
    exact sub_eq_zero.mpr (e.intertwines_joint_group (V.polarized x x (V.covers x)).basis
      (W.polarized x x (W.covers x)).basis he hT)
  have hz : V.rightAxis W hw x = ⊥ := by
    refine bot_unique fun T hT => ?_
    obtain ⟨B,⟨hB,h₀⟩,heq⟩ := hT
    have ht := lie_subset_submodule hh hB
    change e.l * L.l B - R.l B * e.l = 0 at ht
    change L.l B = 0 at h₀
    change R.l B = T at heq
    rw [h₀,heq,mul_zero,zero_sub,neg_eq_zero] at ht
    change T = 0
    calc
      T = (T * e.l) * e.v := by rw [mul_assoc,e.lv,mul_one]
      _ = 0 := by rw [ht,zero_mul]
  have hr := V.directSum_point_increment W hw x
  rw [hz,Filtered.rank,bot_inf_eq,sub_self,sub_eq_zero] at hr
  exact hr

end
end ZilberPink.Coordinates.Variation
