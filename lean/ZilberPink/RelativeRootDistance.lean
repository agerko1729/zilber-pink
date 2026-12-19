import ZilberPink.ThresholdOptimization

/-!
# Triangle inequality for root mean square under split threshold tests
-/

namespace ZilberPink.Transport.Law

open Function Set Filter
open scoped Topology
noncomputable section

open MeasureTheory

variable (P Q R : Law)

def norm := Real.sqrt P.second

theorem norm_nonneg : 0 ≤ P.norm := Real.sqrt_nonneg _

theorem norm_sq : P.norm^2 = P.second :=
  Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)

/-- Optimizing the integrated bound avoids constructing a coupling of
    the three laws. Positive slack handles laws of zero second moment. -/
theorem SplitTest.norm_le (h : SplitTest P Q R) : P.norm ≤ Q.norm + R.norm := by
  apply optimize_split Q.norm_nonneg R.norm_nonneg
  intro a b ha hb hab
  simpa only [mul_zero,secondAbove_zero,norm_sq] using h.secondAbove P Q R (s := 0) ha hb le_rfl hab

end
end ZilberPink.Transport.Law
