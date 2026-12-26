import ZilberPink.Spectrum.Adelic.Selection
import ZilberPink.Spectrum.Adelic.Translations
import Mathlib.Topology.Algebra.InfiniteSum.Real
import ZilberPink.Spectrum.Adelic.Addition

/-!
# Stationary tensor prices over the number field

Translation permutes the moment tests. Regularizing the result
of the averaging argument gives invariance of the Borel law
itself, including on the possibly nonmetrizable space of
pointwise price evaluations.
-/

namespace ZilberPink.Spectrum.Adelic
noncomputable section
open Tensor Local Parity
variable {K : Type*} [Field K] [NumberField K] [Scaling K]
    {W : Config ℂ → ℝ} (F : ModularFamily K W)
open MeasureTheory
variable (hw : ∀ C, 0 ≤ W C) (hd : ∀ a b, W (Config.pair a b) = dist a b)
    (τ : ℝ)

def Constraint.translate (i : Constraint K) (a : ℂ) : Constraint K :=
  ⟨i.config.move (· + a), i.array, i.places, i.outside⟩

theorem moment_shift (i : Constraint K) (a : ℂ) (U : Evaluation F τ) :
    moment F τ i (shift F hw hd τ a U).val = moment F τ (i.translate a) U.val := by
  unfold moment Constraint.translate
  simp only [shift_eq, F.translate hw hd]

/-- For every positive coefficient weight there is a single
stationary joint law on all places and all placements. -/
theorem stationary_law [NumberField.IsTotallyComplex K] (hm : F.IsMinimal) (ht : 0 < τ) :
    letI := borel (Evaluation F τ)
    ∃ μ : ProbabilityMeasure (Evaluation F τ), (μ : Measure (Evaluation F τ)).Regular ∧
      (∀ i, 0 ≤ ∫ u, moment F τ i u.val ∂(μ : Measure (Evaluation F τ))) ∧
      ∀ a, Measure.map (shift F hw hd τ a) (μ : Measure (Evaluation F τ)) = μ := by
  borelize (Evaluation F τ)
  obtain ⟨ν,hν⟩ := plane_law F τ hw hd hm ht
  let p i (u : Evaluation F τ) := moment F τ i u.val
  obtain ⟨μ,hr,hμ,_,ha⟩ := Stationary.exists_law (shift F hw hd τ) p
    (shift_continuous F hw hd τ) (fun i => (continuous_moment F τ i).comp continuous_subtype_val)
    (shift_comm F hw hd τ) (fun i a => ⟨i.translate a,funext (moment_shift F hw hd τ i a)⟩) ν hν
  exact ⟨μ,hr,hμ,ha⟩

end
end ZilberPink.Spectrum.Adelic

/-!
## The infinite sum over places

Outside a finite set the local upper bound makes every
summand nonpositive. The finite moment inequalities control
the sum of the absolute values of these remaining terms.
-/

namespace ZilberPink.Spectrum.Adelic
noncomputable section
open Tensor Local Parity
variable {K : Type*} [Field K] [NumberField K] [Scaling K]
    {W : Config ℂ → ℝ} (F : ModularFamily K W)
open MeasureTheory Filter

private theorem all_places {V : Type*} (p : V → ℝ) (s : Finset V)
    (hs : ∀ i ∉ s, p i ≤ 0) (h : ∀ t : Finset V, s ⊆ t → 0 ≤ ∑ i ∈ t, p i) :
    Summable p ∧ 0 ≤ ∑' i, p i := by
  classical
  have hb (t : Finset V) : ∑ i ∈ t, ‖p i‖ ≤ 2 * ∑ i ∈ s, ‖p i‖ := by
    let u := t ∪ s
    have hu : s ⊆ u := Finset.subset_union_right
    have ha : ∑ i ∈ u, ‖p i‖ ≤ 2 * ∑ i ∈ s, ‖p i‖ := by
      have he : ∑ i ∈ u \ s, ‖p i‖ = -(∑ i ∈ u \ s, p i) := by
        rw [←Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i hi => abs_of_nonpos (hs i (Finset.mem_sdiff.mp hi).2)
      have hm : ∑ i ∈ s, p i ≤ ∑ i ∈ s, ‖p i‖ := Finset.sum_le_sum fun _ _ => le_abs_self _
      linarith only [he, hm, h u hu, Finset.sum_sdiff (f:=p) hu,
        Finset.sum_sdiff (f:=fun i => ‖p i‖) hu]
    exact (Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
      (fun _ _ _ => norm_nonneg _)).trans ha
  have hp : Summable p := (summable_of_sum_le (fun _ => norm_nonneg _) hb).of_norm
  exact ⟨hp,ge_of_tendsto hp.hasSum ((eventually_ge_atTop s).mono h)⟩

variable (τ : ℝ) [MeasurableSpace (Evaluation F τ)] [BorelSpace (Evaluation F τ)]
   (μ : ProbabilityMeasure (Evaluation F τ)) (C : Config ℂ) (X : Regular C.leg K)

def contribution (v : Places K) : ℝ :=
  Scaled.weight v * ((∫ u, Real.log (u.val.val C v X.val) ∂(μ : Measure (Evaluation F τ))) -
    F.prices C (ofRaw X.val))

theorem log_integrable (v : Places K) :
    Integrable (fun u : Evaluation F τ => Real.log (u.val.val C v X.val)) (μ : Measure (Evaluation F τ)) := by
  have hc : Continuous (fun u : Evaluation F τ => Real.log (u.val.val C v X.val)) :=
    (((continuous_coordinate C v X.val).comp continuous_subtype_val).comp continuous_subtype_val).log
      fun u => (Point.positive F τ u.val C v X).ne'
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem global_sum (hμ : ∀ i, 0 ≤ ∫ u, moment F τ i u.val ∂(μ : Measure (Evaluation F τ))) :
    Summable (contribution F τ μ C X) ∧ 0 ≤ ∑' v, contribution F τ μ C X v := by
  obtain ⟨s,_,hs⟩ := Scaled.exists_norm_support X
  apply all_places _ s
  · intro v hv
    apply mul_nonpos_of_nonneg_of_nonpos (Scaled.weight_pos v).le
    apply sub_nonpos.mpr
    have h (u : Evaluation F τ) : Real.log (u.val.val C v X.val) ≤ F.prices C (ofRaw X.val) := by
      have he := (u.val.property C v X.val).2.1
      rw [ceiling,hs v hv, Real.one_rpow,mul_one] at he
      exact (Real.log_le_iff_le_exp (Point.positive F τ u.val C v X)).mpr he
    simpa only [integral_const,probReal_univ,one_smul] using
      integral_mono (log_integrable F τ μ C X v) (integrable_const _) h
  intro t ht
  have he := hμ ⟨C,X,t,fun v hv => (hs v (fun hj => hv (ht hj))).le⟩
  let g v (u : Evaluation F τ) :=
    Scaled.weight v * (Real.log (u.val.val C v X.val) - F.prices C (ofRaw X.val))
  have hi v : Integrable (g v) (μ : Measure (Evaluation F τ)) :=
    ((log_integrable F τ μ C X v).sub (integrable_const _)).const_mul _
  have hg v : ∫ u, g v u ∂(μ : Measure (Evaluation F τ)) = contribution F τ μ C X v := by
    unfold g contribution
    rw [integral_const_mul,integral_sub (log_integrable F τ μ C X v) (integrable_const _),
      integral_const,probReal_univ,one_smul]
  change 0 ≤ ∫ u, ∑ v ∈ t, g v u ∂(μ : Measure (Evaluation F τ)) at he
  rwa [integral_finsetSum t (fun v _ => hi v),Finset.sum_congr rfl (fun v _ => hg v)] at he

end
end ZilberPink.Spectrum.Adelic

/-!
## Stationary adelic comparison over the number field

The law is joint over all places. Its product inequality holds
in expectation. The local rules hold for every evaluation in
its sample space. This is conditional on the minimal modular
plane. The conclusions use spectral widths.
-/

namespace ZilberPink.Spectrum.Adelic
noncomputable section
open Tensor Local Parity
variable {K : Type*} [Field K] [NumberField K] [Scaling K]
    {W : Config ℂ → ℝ} (F : ModularFamily K W)
open MeasureTheory
variable (hw : ∀ C, 0 ≤ W C) (hd : ∀ a b, W (Config.pair a b) = dist a b)
    (τ : ℝ)

/-- The law is translation invariant. For each nonzero placed
tensor the weighted differences of expected log price and
geometric price are summable with nonnegative sum. -/
theorem stationary_prices [NumberField.IsTotallyComplex K] (hm : F.IsMinimal) (ht : 0 < τ) :
    letI := borel (Evaluation F τ)
    ∃ μ : ProbabilityMeasure (Evaluation F τ), (μ : Measure (Evaluation F τ)).Regular ∧
      (∀ a, Measure.map (shift F hw hd τ a) (μ : Measure (Evaluation F τ)) = μ) ∧
      ∀ (C : Config ℂ) (X : Regular C.leg K),
        Summable (contribution F τ μ C X) ∧ 0 ≤ ∑' v, contribution F τ μ C X v := by
  borelize (Evaluation F τ)
  obtain ⟨μ,hr,hm',ha⟩ := stationary_law F hw hd τ hm ht
  exact ⟨μ,hr,ha,fun C X => global_sum F τ μ C X hm'⟩

end
end ZilberPink.Spectrum.Adelic

/-!
## The logarithmic height bounds the expected comparison gaps

This is the consequence of the product inequality following
the price theorem in §A1 of OpenAI, *Adelic comparison for
tensors and Hodge filtrations*. The local norm uses the
Euclidean norm at infinity and the maximum at finite places.
-/

namespace ZilberPink.Spectrum
noncomputable section
variable {K : Type*} [Field K] [NumberField K] [Scaling K]

namespace Scaled
variable {ι : Type} [Fintype ι] [DecidableEq ι] (X : Regular ι K)

theorem log_norm_support :
    ∃ s : Finset (Places K), ∀ v ∉ s, Real.log ((placesNorm v).norm X.val) = 0 := by
  obtain ⟨s,_,hs⟩ := exists_norm_support X
  exact ⟨s,fun v hv => by rw [hs v hv,Real.log_one]⟩

theorem summable_weighted_log_norm :
    Summable (fun v => weight v * Real.log ((placesNorm v).norm X.val)) := by
  obtain ⟨s,hs⟩ := log_norm_support X
  exact summable_of_ne_finset_zero (s:=s) fun v hv => by rw [hs v hv,mul_zero]

/-- The two changes at a rescaled finite place cancel. -/
theorem weighted_log_norm (v : Places K) :
    weight v * Real.log ((placesNorm v).norm X.val) =
      Spectrum.weight v * Real.log ((Spectrum.placesNorm v).norm X.val) := by
  rcases v with v | v
  · rfl
  have hn := ((Spectrum.placesNorm (.inr v)).pos X.val).mpr X.property
  rw [finite_norm,Real.log_rpow hn,weight,mul_assoc,mul_inv_cancel_left₀ (Scaling.pos v).ne']

def logHeight : ℝ := ∑' v, weight v * Real.log ((placesNorm v).norm X.val)

theorem logHeight_nonneg : 0 ≤ logHeight X := by
  obtain ⟨s,_,hs⟩ := exists_norm_support X
  unfold logHeight
  rw [tsum_eq_sum (s:=s) (fun v hv => by rw [hs v hv,Real.log_one,mul_zero])]
  obtain ⟨i,hi⟩ := X.property
  have hl (v : Places K) : placesAbs v (X.val.val i) ≤ (placesNorm v).norm X.val := by
    simpa only [placesNorm_a] using (placesNorm v).entry_le X.val i
  refine (log_product_nonneg s hi (fun v hv => (hl v).trans_eq (hs v hv))).trans ?_
  exact Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
    (Real.log_le_log ((placesAbs v).pos hi) (hl v)) (weight_pos v).le

end Scaled

namespace Adelic
open Tensor MeasureTheory
variable {W : Config ℂ → ℝ} (F : ModularFamily K W) (τ : ℝ)

section
variable (C : Config ℂ) (X : Regular C.leg K) (v : Places K)

def comparisonGap (u : Evaluation F τ) : ℝ :=
  F.prices C (ofRaw X.val) + τ * Real.log ((Scaled.placesNorm v).norm X.val) -
    Real.log (u.price C v X.val)

theorem log_price_le (u : Evaluation F τ) :
    Real.log (u.price C v X.val) ≤ F.prices C (ofRaw X.val) + τ * Real.log ((Scaled.placesNorm v).norm X.val) := by
  have h := Real.log_le_log (Point.positive F τ u.val C v X) (u.val.property C v X.val).2.1
  have hn := ((Scaled.placesNorm v).pos X.val).mpr X.property
  rw [ceiling, Real.log_mul (Real.exp_ne_zero _) (Real.rpow_pos_of_pos hn τ).ne',
    Real.log_exp,Real.log_rpow hn] at h
  exact h

theorem comparisonGap_nonneg (u : Evaluation F τ) : 0 ≤ comparisonGap F τ C X v u :=
  sub_nonneg.mpr (log_price_le F τ C X v u)

end
section
variable [MeasurableSpace (Evaluation F τ)] [BorelSpace (Evaluation F τ)]
    (μ : ProbabilityMeasure (Evaluation F τ)) (C : Config ℂ) (X : Regular C.leg K) (v : Places K)

theorem comparisonGap_integrable :
    Integrable (comparisonGap F τ C X v) (μ : Measure (Evaluation F τ)) :=
  (integrable_const _).sub (log_integrable F τ μ C X v)

def weightedGap : ℝ :=
  Scaled.weight v * ∫ u, comparisonGap F τ C X v u ∂(μ : Measure (Evaluation F τ))

omit [BorelSpace (Evaluation F τ)] in
theorem weightedGap_nonneg : 0 ≤ weightedGap F τ μ C X v :=
  mul_nonneg (Scaled.weight_pos v).le (integral_nonneg (comparisonGap_nonneg F τ C X v))

theorem weightedGap_eq :
    weightedGap F τ μ C X v =
      τ * (Scaled.weight v * Real.log ((Scaled.placesNorm v).norm X.val)) - contribution F τ μ C X v := by
  unfold weightedGap comparisonGap Evaluation.price contribution
  rw [integral_sub (integrable_const _) (log_integrable F τ μ C X v),
    integral_const,probReal_univ,one_smul]
  ring

/-- Only summability of the price contributions is needed for
the exact expression of the total expected gap. -/
theorem weightedGap_hasSum (hs : Summable (contribution F τ μ C X)) :
    HasSum (weightedGap F τ μ C X) (τ * Scaled.logHeight X - ∑' v, contribution F τ μ C X v) := by
  have h := ((Scaled.summable_weighted_log_norm X).hasSum.mul_left τ).sub hs.hasSum
  exact h.congr_fun (fun v => weightedGap_eq F τ μ C X v)

theorem weightedGap_bound (hs : Summable (contribution F τ μ C X))
    (hp : 0 ≤ ∑' v, contribution F τ μ C X v) :
    Summable (weightedGap F τ μ C X) ∧ ∑' v, weightedGap F τ μ C X v ≤ τ * Scaled.logHeight X := by
  have h := weightedGap_hasSum F τ μ C X hs
  exact ⟨h.summable,h.tsum_eq.le.trans (sub_le_self _ hp)⟩

end

/-- The product inequality and the height bound hold for the
same translation-invariant law, on every nonzero tensor. -/
theorem stationary_comparison [NumberField.IsTotallyComplex K]
    (hw : ∀ D, 0 ≤ W D) (hd : ∀ a b, W (Config.pair a b) = dist a b)
    (hm : F.IsMinimal) (ht : 0 < τ) :
    letI := borel (Evaluation F τ)
    ∃ μ : ProbabilityMeasure (Evaluation F τ), (μ : Measure (Evaluation F τ)).Regular ∧
      (∀ a, Measure.map (shift F hw hd τ a) (μ : Measure (Evaluation F τ)) = μ) ∧
      ∀ (C : Config ℂ) (X : Regular C.leg K),
        (Summable (contribution F τ μ C X) ∧ 0 ≤ ∑' v, contribution F τ μ C X v) ∧
        Summable (weightedGap F τ μ C X) ∧ ∑' v, weightedGap F τ μ C X v ≤ τ * Scaled.logHeight X := by
  borelize (Evaluation F τ)
  obtain ⟨μ,hr,ha,h⟩ := stationary_prices F hw hd τ hm ht
  exact ⟨μ,hr,ha,fun C X => ⟨h C X, weightedGap_bound F τ μ C X (h C X).1 (h C X).2⟩⟩

end Adelic
end
end ZilberPink.Spectrum

/-!
## A single obstruction for stationary prices

The choice of plane is independent of the norm exponent.
OpenAI, *Arithmetic tensor geometry*, Theorem 5.8, supplies
a Euclidean flat in the preprint. The failure of the rational
comparison on the right below is still an open obligation here.
-/

namespace ZilberPink.Spectrum.Adelic
noncomputable section
open Tensor Local MeasureTheory

/-- On the left one plane works for all positive norm exponents.
For each exponent the joint law works for all tensors and placements. -/
theorem stationary_plane_iff (K : Type*) [Field K] [NumberField K]
    [Scaling K] [NumberField.IsTotallyComplex K] :
    (∃ (W : Config ℂ → ℝ) (F : ModularFamily K W)
       (hw : ∀ C, 0 ≤ W C) (hd : ∀ a b, W (Config.pair a b) = dist a b),
      F.IsMinimal ∧ ∀ τ : ℝ, 0 < τ →
        letI := borel (Evaluation F τ)
        ∃ μ : ProbabilityMeasure (Evaluation F τ), (μ : Measure (Evaluation F τ)).Regular ∧
          (∀ a, Measure.map (shift F hw hd τ a) (μ : Measure (Evaluation F τ)) = μ) ∧
          ∀ (C : Config ℂ) (X : Regular C.leg K),
            (Summable (contribution F τ μ C X) ∧ 0 ≤ ∑' v, contribution F τ μ C X v) ∧
            Summable (weightedGap F τ μ C X) ∧ ∑' v, weightedGap F τ μ C X v ≤ τ * Scaled.logHeight X) ↔
      ¬blocked (across ℚ) (around ℚ) := by
  rw [← plane_iff_rational_obstruction K]
  refine ⟨fun ⟨W,F,hW,hpair,_,_⟩ => ⟨W,F,hW,hpair⟩, fun h => ?_⟩
  obtain ⟨W,F,hW,hpair,hmin,_⟩ := minimal_plane_of_square K ((plane_iff_square K).mp h)
  exact ⟨W,F,hW,hpair,hmin,fun τ => stationary_comparison F τ hW hpair hmin⟩

end
end ZilberPink.Spectrum.Adelic
