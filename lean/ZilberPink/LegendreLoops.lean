import ZilberPink.LegendreShears
import ZilberPink.TransvectionLoops

/-!
# Independent unipotent loops for the parameters z and z minus one
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}

open AffineLine

theorem crossing_loop (V W : Variation (model triple) 2) (a b : Place)
    (he : (W.transportChange (crosses a)).l = (W.transportChange (crosses b)).l)
    (hb : (V.transportChange (crosses b)).l = 1)
    (ha : (V.transportChange (crosses a)).l ≠ 1 ∧ ((V.transportChange (crosses a)).l-1)^2 = 0) :
    V.HasUnipotentLoop W above := by
  apply (V.hasUnipotentLoop_iff_path W).mpr
  refine ⟨(crosses a).trans (crosses b).symm,?_,?_⟩
  · rw [W.transportChange_trans_mul,W.transportChange_symm,
      RationalChange.eq_of_left_eq he,inv_mul_cancel]
    rfl
  have hid : V.transportChange (crosses b) = 1 := RationalChange.eq_of_left_eq hb
  rw [V.transportChange_trans_mul,V.transportChange_symm,hid,inv_one,one_mul]
  exact ha

theorem first_loop : first.variation.HasUnipotentLoop second.variation above := by
  let a : Place := ⟨-1,by norm_num [triple]⟩
  let b : Place := ⟨1/2,by norm_num [triple]⟩
  apply crossing_loop _ _ a b
  · rw [second_travel,second_travel]
    norm_num [a,b,Patch.pick]
  · rw [first_travel,show Patch.pick (b.1:ℂ) = .middle by norm_num [b,Patch.pick]]
    exact Patch.middle_travel
  rw [first_travel,show Patch.pick (a.1:ℂ) = .left by norm_num [a,Patch.pick]]
  exact Patch.left_unipotent

theorem second_loop : second.variation.HasUnipotentLoop first.variation above := by
  let a : Place := ⟨3,by norm_num [triple]⟩
  let b : Place := ⟨3/2,by norm_num [triple]⟩
  apply crossing_loop _ _ a b
  · rw [first_travel,first_travel]
    norm_num [a,b,Patch.pick]
  · rw [second_travel,show Patch.pick ((b.1:ℂ)-1) = .middle by norm_num [b,Patch.pick]]
    exact Patch.middle_travel
  rw [second_travel,show Patch.pick ((a.1:ℂ)-1) = .right by norm_num [a,Patch.pick]]
  exact Patch.right_unipotent
end
end ZilberPink.Legendre
