import ZilberPink.PeriodCorner
import ZilberPink.ArcResolutionInput

/-!
# Connectedness and density on a unit box with coordinate walls
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open ComplexGerms Module
variable {n k : ℕ} {x : Vec n} {S : Set (Vec n)}

namespace ArcResolution

open PuncturedCube

theorem region_preconnected (d : ℕ) : IsPreconnected (region d) := by
  let F := (exp ∘ (Subtype.val : logRegion d → Vec d))
  have he : range F = region d := by
    ext y
    refine ⟨fun ⟨u,h⟩ => h ▸ exp_mem.mpr u.property,fun hy => ?_⟩
    let v := fun i => Complex.log (y i)
    have hv : exp v = y := funext fun i => Complex.exp_log (hy i).1
    exact ⟨⟨v,exp_mem.mp (hv.symm ▸ hy)⟩,hv⟩
  rw [← he]
  exact isPreconnected_range (continuous_exp.comp continuous_subtype_val)

theorem ball_sub_region : Metric.ball (0 : Vec n) 1 ⊆ closure (region n) := by
  intro y hy
  apply mem_closure_iff_frequently.mpr
  refine ((mem_closure_iff_frequently.mp (dense_torus y)).and_eventually
    (Metric.isOpen_ball.eventually_mem hy)).mono ?_
  exact fun _ h i => ⟨h.1 i,(norm_le_pi_norm _ _).trans_lt (mem_ball_zero_iff.mp h.2)⟩

theorem preconnected_box (I : Set (Fin n)) : IsPreconnected (box I) :=
  (region_preconnected n).subset_closure (region_subset_box I) (inter_subset_left.trans ball_sub_region)

end ArcResolution
end
end ZilberPink.Coordinates
