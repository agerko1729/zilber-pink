import ZilberPink.TubeModelFiber
import ZilberPink.LowFamilyModel

/-!
# The path cover and analytic coordinates of the arithmetic tube
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open RelativeLine Energy.Characters

namespace TubeModel

variable {T : ModelObj} {ht : T.M.StableOverAlgebraics} {q : ℕ} (v : Fin q → Site ht)

variable {F : Family T.M.Points q}

variable {v} (h : Presents v F) (t : T.M.Points)

include h in
theorem Presents.hasBasis : PathCover.HasBasis F.Tube := by
  let e := h.homeo
  intro U hu x hx
  obtain ⟨W,hw,ho,he,hs⟩ := TraceBound.base_hasBasis (obj v).smooth (e ⁻¹' U)
    (hu.preimage e.continuous) (e.symm x) (by simpa using hx)
  exact ⟨e '' W,image_subset_iff.mpr hw,e.isOpenMap W ho,⟨_,he,e.apply_symm_apply x⟩,
    (e.image W).toHomotopyEquiv.simplyConnectedSpace_iff.mp hs⟩

theorem plot_coordinate {d : ℕ} {f : Vec d → (obj v).X} (hf : (obj v).M.Plot f) :
    AnalyticAt ℂ (fun z => AffineLine.coord (f z).val.snd) 0 := by
  let g : Vec d → AffineLine.Space ∅ := fun z => (f z).val.snd
  have hg : (AffineLine.model ∅).Plot g := (regular_coordinate v).preservesPlots hf
  have ha := analyticAt_pi_iff.mp (hg.analytic_chart (show (AffineLine.model ∅).rep (g 0) 0 ≠ 0 by simp)) 1
  simpa only [comp_apply,AffineLine.chart_zero,Matrix.cons_val_one,Matrix.cons_val_zero] using ha

end TubeModel
end
end ZilberPink.Coordinates
