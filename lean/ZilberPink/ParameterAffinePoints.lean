import ZilberPink.ParameterAffineModel

/-!
# Classical topology of the affine principal open in projective coordinates
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

namespace Equation

open Coordinates
namespace Principal
variable {d : ℕ} (I : PrimeChart.Spec d) (p : PrimeChart.Pol d)

def points : region I p ≃ₜ (model I p).Points where
  toFun := (model I p).point ∘ into I p
  invFun := back I p ∘ (model I p).value
  left_inv v := by
    apply Subtype.ext
    change Fin.tail ((model I p).chart 0 (into I p v)) = v.val
    rw [chart_into,Fin.tail_cons]
  right_inv x := congrArg (model I p).point (inverse I p ((model I p).value x))
  continuous_toFun := by
    apply continuous_iff_continuousAt.mpr
    intro v U hU
    let M := model I p
    obtain ⟨V,hV,hsub⟩ := ((M.eventually_point_iff (into I p v) (· ∈ U)).mp hU).in_chart (nonzero I p _)
    rw [chart_into] at hV
    have hc : Continuous (fun y : region I p => (Fin.cons 1 y.val : Vec (d+1))) := by fun_prop
    change ∀ᶠ y in 𝓝 v, M.point (into I p y) ∈ U
    filter_upwards [hc.continuousAt hV] with y hy
    exact hsub _ (nonzero I p _) ((chart_into I p y).symm ▸ hy)
  continuous_invFun := by
    have hc : Continuous ((model I p).chart 0 ∘ (model I p).value) :=
      continuous_iff_continuousAt.mpr fun x => (model I p).continuousAt_chart (nonzero I p ((model I p).value x))
    exact (continuous_pi fun i : Fin d => (continuous_apply i.succ).comp hc).subtype_mk _

theorem chart_points (v : region I p) :
    (model I p).chart 0 ((model I p).value (points I p v)) = Fin.cons 1 v.val := chart_into I p v

end Principal

end Equation
end
end ZilberPink.Energy.Characters
