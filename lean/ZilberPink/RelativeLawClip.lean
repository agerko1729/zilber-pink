import ZilberPink.RelativeLawTight

/-!
# Weak convergence of nonnegative bounded continuous truncations
-/

namespace ZilberPink.Transport.Law

open Function Set Filter
open scoped Topology
noncomputable section

open MeasureTheory

open scoped BoundedContinuousFunction
variable {f : ℝ → ℝ} (hf : Continuous f) (hn : ∀ x, 0 ≤ f x)

include hf hn in
def clip (r : ℝ) (hr : 0 ≤ r) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨fun x => min (f x) r,hf.min continuous_const⟩ r (by
    intro x y
    rw [Real.dist_eq,abs_le]
    change -r ≤ min (f x) r - min (f y) r ∧ min (f x) r - min (f y) r ≤ r
    constructor <;> linarith only [le_min (hn x) hr,le_min (hn y) hr,min_le_right (f x) r,min_le_right (f y) r])

include hf hn

theorem clip_int (ν : ProbabilityMeasure ℝ) {r : ℝ} (hr : 0 ≤ r) :
    Integrable (fun x => min (f x) r) (ν:Measure ℝ) := by
  refine (integrable_const r).mono' (hf.min continuous_const).aestronglyMeasurable ?_
  exact .of_forall fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (le_min (hn x) hr)]; exact min_le_right _ _

theorem clip_limit {I : Type*} {l : Filter I} {P : I → Law} {ν : ProbabilityMeasure ℝ}
    (ht : Tendsto (fun i => (P i).pm) l (𝓝 ν)) {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun i => ∫ x, min (f x) r ∂(P i).μ) l (𝓝 (∫ x, min (f x) r ∂(ν:Measure ℝ))) :=
  ((ProbabilityMeasure.continuous_integral_boundedContinuousFunction (clip hf hn r hr)).tendsto _).comp ht

end
end ZilberPink.Transport.Law
