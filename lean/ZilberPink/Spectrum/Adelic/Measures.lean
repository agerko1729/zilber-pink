import ZilberPink.Spectrum.Adelic.FiniteRules
import ZilberPink.Spectrum.Adelic.ComplexRules
import ZilberPink.Spectrum.Adelic.Product

/-!
# Laws on completed fields

Use the Borel structure for pointwise convergence on the whole
function space. A continuous equivariant extension to a larger
coefficient field sends the stationary law to a stationary
probability there. Every function in its support comes from
one arithmetic evaluation on all placements simultaneously.
This is the distribution in §A9 of OpenAI, *Adelic comparison
for tensors and Hodge filtrations*.
-/

namespace ZilberPink.Spectrum.Adelic
noncomputable section
open Tensor Local Parity
variable {K : Type*} [Field K] [NumberField K] [Scaling K]
    {W : Config ℂ → ℝ} (F : ModularFamily K W)
open MeasureTheory
variable (hw : ∀ C, 0 ≤ W C) (hd : ∀ a b, W (Config.pair a b) = dist a b)
    {τ : ℝ} {L : Type*} [Field L]

/-- Each coordinate is the exponential of the local price. -/
abbrev LocalValues (L : Type*) := ∀ C : Config ℂ, Raw C.leg L → ℝ

def translateValues (a : ℂ) (p : LocalValues L) : LocalValues L :=
  fun C T => p (C.move (· + a)) T

omit [Field L] in
theorem translateValues_continuous (a : ℂ) : Continuous (translateValues (L:=L) a) :=
  continuous_pi fun C => continuous_apply (C.move (· + a))

/-- The three properties needed to transport the law at one place. -/
structure LocalExtension (τ : ℝ) (v : Places K) (f : K →+* L) where
  values : Evaluation F τ → LocalValues L
  continuous : Continuous values
  agrees : ∀ z C A, values z C (A.mapField f) = z.price C v A
  equivariant : ∀ z a, values (shift F hw hd τ a z) = translateValues a (values z)

namespace LocalExtension

variable {F hw hd} {v : Places K} {f : K →+* L} (E : LocalExtension F hw hd τ v f)
    [MeasurableSpace (Evaluation F τ)] [BorelSpace (Evaluation F τ)]
    [MeasurableSpace (LocalValues L)] [BorelSpace (LocalValues L)]
    (μ : ProbabilityMeasure (Evaluation F τ))

def law : Measure (LocalValues L) := Measure.map E.values (μ : Measure (Evaluation F τ))

instance : IsProbabilityMeasure (E.law μ) :=
  Measure.isProbabilityMeasure_map E.continuous.aemeasurable

theorem support : (E.law μ).support ⊆ Set.range E.values := by
  have hc := (isCompact_range E.continuous).isClosed
  refine Measure.support_subset_of_isClosed hc ?_
  change ∀ᵐ p ∂(Measure.map E.values (μ : Measure (Evaluation F τ))), p ∈ Set.range E.values
  exact (ae_map_iff E.continuous.aemeasurable hc.measurableSet).mpr
    (Filter.Eventually.of_forall fun u => ⟨u,rfl⟩)

theorem stationary (a : ℂ)
    (h : Measure.map (shift F hw hd τ a) (μ : Measure (Evaluation F τ)) = μ) :
    Measure.map (translateValues a) (E.law μ) = E.law μ := by
  have he : translateValues a ∘ E.values = E.values ∘ shift F hw hd τ a :=
    funext fun z => (E.equivariant z a).symm
  unfold law
  rw [Measure.map_map (translateValues_continuous a).measurable E.continuous.measurable,
    he, ← Measure.map_map E.continuous.measurable (shift_continuous _ _ _ _ _).measurable, h]

/-- Arithmetic tensors have the same expected log prices. -/
theorem expectation (C : Config ℂ) (A : Raw C.leg K) :
    (∫ p, Real.log (p C (A.mapField f)) ∂E.law μ) =
      ∫ z, Real.log (z.price C v A) ∂(μ : Measure (Evaluation F τ)) := by
  have hc : Continuous (fun p : LocalValues L => p C (A.mapField f)) :=
    (continuous_apply _).comp (continuous_apply C)
  unfold law
  rw [integral_map E.continuous.aemeasurable hc.measurable.log.aestronglyMeasurable]
  exact integral_congr_ae (Filter.Eventually.of_forall fun z => congrArg Real.log (E.agrees z C A))

end LocalExtension

def complexExtension [NumberField.IsTotallyComplex K] (ht : 0 < τ) (v : NumberField.InfinitePlace K) :
    LocalExtension F hw hd τ (.inl v) v.embedding where
  values z C T := z.complexPrice ht hw C v T
  continuous :=
    continuous_pi fun C => continuous_pi fun T => Evaluation.continuous_complexPrice ht hw C v T
  agrees z C A := z.complex_map ht hw C v A
  equivariant z a := funext fun C => funext fun T => z.complex_shift ht hw C v hd a T

/-- At a finite place use Mathlib's adic completion. -/
def finiteExtension (ht : 0 < τ) (v : NumberField.FinitePlace K) :
    LocalExtension F hw hd τ (.inr v) (embed v) where
  values z C T := z.finitePrice ht hw C v T
  continuous :=
    continuous_pi fun C => continuous_pi fun T => Evaluation.continuous_finitePrice ht hw C v T
  agrees z C A := z.finite_map ht hw C v A
  equivariant z a := funext fun C => funext fun T => z.finite_shift ht hw C v hd a T

end
end ZilberPink.Spectrum.Adelic
