import ZilberPink.RelativeUnique
import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Weak convergence of nonnegative bounded continuous truncations
-/

/-!
## Compactness of relative laws with uniformly bounded second moments
-/

namespace ZilberPink.Transport.Law

open Function Set Filter
open scoped Topology
noncomputable section

open MeasureTheory

def pm (P : Law) : ProbabilityMeasure ℝ := ⟨P.μ,P.prob⟩

theorem markov (P : Law) {r : ℝ} (hr : 1 ≤ r) :
    P.μ.real (Icc (-r) r)ᶜ * r ≤ P.second := by
  let s := (Icc (-r) r)ᶜ
  have hs : MeasurableSet s := measurableSet_Icc.compl
  have h := integral_mono ((integrable_const (μ := P.μ) r).indicator hs) P.sq_integrable (by
    intro x
    by_cases hx : x ∈ s
    · rw [indicator_of_mem hx]
      have he : r < |x| := lt_of_not_ge fun h => hx (abs_le.mp h)
      nlinarith only [hr,he,sq_abs x]
    rw [indicator_of_notMem hx]
    exact sq_nonneg _)
  rwa [integral_indicator hs,setIntegral_const,smul_eq_mul] at h

def boundedMoments (C : ℝ) := {ν | ∃ P : Law, P.second ≤ C ∧ P.pm = ν}

theorem compact_laws (C : ℝ) : IsCompact (closure (boundedMoments C)) := by
  apply isCompact_closure_of_isTightMeasureSet
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  by_cases he : ε = ⊤
  · exact ⟨∅,isCompact_empty,fun _ _ => by rw [he]; exact le_top⟩
  have he' := ENNReal.toReal_pos hε.ne' he
  let r := max 1 (C/ε.toReal)
  have hr : 1 ≤ r := le_max_left _ _
  refine ⟨Icc (-r) r,isCompact_Icc,?_⟩
  rintro _ ⟨_,⟨P,hP,rfl⟩,rfl⟩
  have hC : C ≤ r*ε.toReal := (div_le_iff₀ he').mp (le_max_right _ _)
  have hb : P.μ.real (Icc (-r) r)ᶜ ≤ ε.toReal := by
    apply le_of_mul_le_mul_right _ (zero_lt_one.trans_le hr)
    rw [mul_comm ε.toReal r]
    exact (P.markov hr).trans (hP.trans hC)
  exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) he).mp hb

end
end ZilberPink.Transport.Law

/-! ## Integrals of truncated functions -/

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
