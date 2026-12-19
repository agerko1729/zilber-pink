import ZilberPink.ABIDirections
import ZilberPink.ABIConnection

/-!
# Charts sharing the differential equation and its initial data
-/

namespace ZilberPink.Coordinates.Jets

open Filter Precision Locus MvPolynomial Separation
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {n r j : ℕ}
local notation "ν" => n+r*r

structure Probe (s : Finset (Fin (n+r*r))) (p : ℕ → PolyField (n+r*r)) (R : Rows n r) where
  index : ℕ
  center : Vec (n+r*r)
  chart : Chart s (p index) center
  φ : Vec (dimension s) → Mat r
  valid : R.On chart.c φ

namespace Probe

variable {s : Finset (Fin (n+r*r))} {p : ℕ → PolyField (n+r*r)} {R : Rows n r} (P : Probe (n := n) (r := r) s p R) (v : Fin (n+r*r) → Fin j)

def base (P : Probe (n := n) (r := r) s p R) (v : Fin ν → Fin j) : ℂ → Vec ν := P.chart.c ∘ line (axes s (grid v))

def frame (P : Probe (n := n) (r := r) s p R) (v : Fin ν → Fin j) : ℂ → Mat r := twist P.φ ∘ line (axes s (grid v))

theorem base_analytic : AnalyticAt ℂ (P.base v) 0 := (along_line P.chart.analytic _).1

theorem frame_analytic : AnalyticAt ℂ (P.frame v) 0 := (along_line P.valid.analytic _).1

theorem base_zero : P.base v 0 = P.center := by rw [base,Function.comp_apply,map_zero,P.chart.center]

theorem frame_zero : P.frame v 0 = 1 := by rw [frame,Function.comp_apply,map_zero,P.valid.start]

theorem base_velocity : ∀ᶠ t in 𝓝 0,
    fderiv ℂ (P.base v) t 1 = (atPoint (p P.index) (P.base v t))⁻¹.mulVec (mask s (grid v)) :=
  P.chart.line_velocity (grid v)

theorem frame_velocity (i k : Fin r) : ∀ᶠ t in 𝓝 0,
    deriv (fun z => P.frame v z i k) t =
      -((FrameTuple.matrix n r (P.base v t))⁻¹ * R.value (P.base v t) (fderiv ℂ (P.base v) t 1) * P.frame v t) i k := by
  let w := axes s (grid v)
  let e := (Matrix.entryLinearMap ℂ ℂ i k).toContinuousLinearMap
  have ht : Tendsto (line w) (𝓝 0) (𝓝 0) := by simpa only [map_zero] using (line w).continuous.tendsto 0
  filter_upwards [(P.frame_analytic v).eventually_analyticAt,(along_line P.chart.analytic w).2,
    (along_line P.valid.analytic w).2,ht.eventually P.valid.equation] with t ha hb hf he
  change fderiv ℂ (e ∘ P.frame v) t 1 = _
  have hh := (e.hasFDerivAt.comp t ha.differentiableAt.hasFDerivAt).fderiv
  rw [hh,ContinuousLinearMap.comp_apply]
  change fderiv ℂ (P.base v) t 1 = _ at hb
  change fderiv ℂ (P.frame v) t 1 = _ at hf
  have h := congrArg (fun T : Mat r => T i k) (hf.trans (he w))
  rw [hb]
  exact h

end Probe
end
end ZilberPink.Coordinates.Jets
