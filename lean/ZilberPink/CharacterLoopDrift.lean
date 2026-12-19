import ZilberPink.CharacterChangeCoherence

/-!
# Pointed homotopy of nearby loops in moving complements
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

open PathCover unitInterval
namespace Change

variable {X Y : Plane} (e : Change X Y) (α : Path X.w X.w) (β : Path Y.w Y.w)

/-- Compare a continuously displaced loop with the reference marking by
measuring both displacements relative to each deleted point. -/
theorem homotopic_of_drift (hs : e.Small)
    (h : ∀ p ∈ X.P, ∀ t : I, ‖(β t).val - e.map p - ((α t).val-p)‖ ≤ (1/2:ℝ)*‖(α t).val-p‖) :
    (e.onPath α).Homotopic β := by
  let H := fun w : I × I => (1-(w.1:ℝ)) • e.map (α w.2).val + (w.1:ℝ) • (β w.2).val
  have hc : Continuous H := by unfold H; fun_prop
  have hi (s t : I) : H (s,t) ∈ punctured Y.P := by
    let x := (α t).val
    let p := e.map.symm (H (s,t))
    have he : H (s,t) = e.map p := (e.map.apply_symm_apply _).symm
    rw [← e.image]
    refine ⟨p,?_,he.symm⟩
    intro hp
    let u := e.map x-e.map p-(x-p)
    let v := (β t).val-e.map p-(x-p)
    have hh : (1-(s:ℝ)) • u + (s:ℝ) • v = p-x := by
      dsimp only [u,v,x,H] at he ⊢
      simp only [Complex.real_smul,Complex.ofReal_sub,Complex.ofReal_one] at he ⊢
      linear_combination he
    have ht := norm_add_le ((1-(s:ℝ)) • u) ((s:ℝ) • v)
    rw [hh,norm_sub_rev p x,norm_smul,norm_smul,Real.norm_of_nonneg s.2.1,
      Real.norm_of_nonneg (sub_nonneg.mpr s.2.2)] at ht
    have hu : ‖u‖ ≤ (1/2:ℝ)*‖x-p‖ := (hs.increments x p).trans (by gcongr; norm_num)
    have hv : ‖v‖ ≤ (1/2:ℝ)*‖x-p‖ := h p hp t
    have hxy : x = p := sub_eq_zero.mp (norm_le_zero_iff.mp (by
      nlinarith only [ht,mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr s.2.2),mul_le_mul_of_nonneg_left hv s.2.1]))
    exact (α t).property (show x ∈ X.P from hxy.symm ▸ hp)
  refine ⟨{
    toFun := fun p => ⟨H p,hi p.1 p.2⟩
    continuous_toFun := hc.subtype_mk _
    map_zero_left := fun t => Subtype.ext (show H (0,t) = e.map (α t).val by simp [H])
    map_one_left := fun t => Subtype.ext (show H (1,t) = (β t).val by simp [H])
    prop' := ?_ }⟩
  intro s t ht
  have he : (β t).val = e.map (α t).val := by
    rcases ht with h|h
    · rw [h,α.source,β.source,e.center]
    rw [mem_singleton_iff.mp h,α.target,β.target,e.center]
  apply Subtype.ext
  change (1-(s:ℝ)) • e.map (α t).val + (s:ℝ) • (β t).val = e.map (α t).val
  rw [he,← add_smul,sub_add_cancel,one_smul]

end Change

end
end ZilberPink.Energy.Characters
