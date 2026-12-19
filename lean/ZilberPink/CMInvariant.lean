import ZilberPink.CMModular
import ZilberPink.LegendreDelta

/-!
# A symmetric level-one function of three discriminant quotients
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

namespace Delta

open CM

/-- The normalization with constant coefficient $-24$ at infinity. -/
def J (z : ℂ) : ℂ := -(h z * g z + g z * g (z+1) + g (z+1) * h z)

theorem modular_J : Modular J := by
  refine ⟨fun z hz => ?_,fun z hz => ?_,fun z hz => ?_⟩
  · have ha := analytic_h hz
    have hb := analytic_g hz
    have hu : AnalyticAt ℂ (fun t : ℂ => t+1) z := analyticAt_id.add analyticAt_const
    have hc : AnalyticAt ℂ (fun t => g (t+1)) z :=
      (analytic_g (add_one_pos hz)).comp (f := fun t : ℂ => t+1) hu
    exact (((ha.mul hb).add (hb.mul hc)).add (hc.mul ha)).neg
  · rw [J,J,h_neg_inv hz,g_neg_inv hz,g_neg_inv_add_one hz]
    ring
  rw [J,J,h_add_one hz,show z+1+1=z+2 by ring,g_add_two hz]
  ring

end Delta
end
end ZilberPink.Legendre
