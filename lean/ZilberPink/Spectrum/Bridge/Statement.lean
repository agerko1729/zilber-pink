import ZilberPink.Spectrum.Bridge.Padding

/-!
# Terms of the adelic bridge inequality

The partial comparison uses expected prices at infinity and
above two and weighted log norms elsewhere. The movement
bound ensures that the geometric deficit is nonnegative.
See §A10 of OpenAI, *Adelic comparison for tensors and
Hodge filtrations*.
-/

namespace ZilberPink.Spectrum
open NumberField MeasureTheory Tensor
noncomputable section
variable {K : Type*} [Field K] [NumberField K] {W : Config ℂ → ℝ}

namespace Adelic
variable [Scaling K] {F : ModularFamily K W} {τ : ℝ}
    [MeasurableSpace (Evaluation F τ)] [BorelSpace (Evaluation F τ)]

theorem bridgeSum_places (μ : ProbabilityMeasure (Evaluation F τ)) (C : Config ℂ) (X : Regular C.leg K) :
    bridgeSum μ C X = (∑ v ∈ measuredPlaces K, contribution F τ μ C X v) +
      τ * ∑' v : {v : Places K // v ∉ measuredPlaces K},
        Scaled.weight v.val * Real.log ((Scaled.placesNorm v.val).norm X.val) := by
  let n (v : Places K) := Scaled.weight v * Real.log ((Scaled.placesNorm v).norm X.val)
  have he : Scaled.logHeight X = (∑ v ∈ measuredPlaces K, n v) +
      ∑' v : {v : Places K // v ∉ measuredPlaces K}, n v.val :=
    ((Scaled.summable_weighted_log_norm X).sum_add_tsum_subtype_compl (measuredPlaces K)).symm
  have hd : (∑ v ∈ measuredPlaces K, weightedGap F τ μ C X v) =
      τ * (∑ v ∈ measuredPlaces K, n v) - ∑ v ∈ measuredPlaces K, contribution F τ μ C X v := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ => weightedGap_eq F τ μ C X v
  change τ * Scaled.logHeight X - (∑ v ∈ measuredPlaces K, weightedGap F τ μ C X v) = _
  rw [he,hd]
  dsimp only [n]
  ring

end Adelic

namespace Phase
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nontrivial ι]

theorem separate_price (F : ModularFamily K W) (hw : ∀ C, 0 ≤ W C)
    (hd : ∀ a b, W (Config.pair a b) = dist a b)
    (X : Regular ι K) (s : ι → Option Bool) (x : ι → ℂ) {g : ℝ} (hg : 0 ≤ g) {d : ℕ}
    (hD : ∀ b, ∏ i, sideDim X s b i = d) :
    F.prices (Config.of (separate s x g)) (ofRaw X.val) ≤
      F.prices (Config.of x) (ofRaw X.val) + 2*g*Real.log d := by
  let w (i : ι) := dist (separate s x g i) (x i) * Real.log (Fintype.card (X.val.site i))
  have hz : ∑ i : {i // s i = none}, w i = 0 :=
    Finset.sum_eq_zero fun i _ => by simp [w,separate,i.property]
  have hb (b : Bool) : ∑ i : Side s b, w i = g * Real.log d := by
    have hp (i : Side s b) : (sideDim X s b i : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨X.property.choose i⟩).ne'
    rw [← hD b, Nat.cast_prod, Real.log_prod (fun i _ => hp i), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : dist (separate s x g i) (x i) = g := by
      simp only [separate, i.property, Option.elim_some, dist_eq_norm, add_sub_cancel_left]
      cases b <;> simp [abs_of_nonneg hg]
    exact congrArg (· * Real.log (sideDim X s b i)) hi
  have he : ∑ i, w i = 2*g*Real.log d := by
    rw [← Fintype.sum_fiberwise s w,Fintype.sum_option,hz,zero_add,Fintype.sum_bool,hb,hb]
    ring
  have h := F.transport hw X.val (separate s x g) x
  simp_rw [hd] at h
  exact sub_le_iff_le_add'.mp ((le_of_abs_le h).trans_eq he)

end Phase
end
end ZilberPink.Spectrum

/-!
## The bridge inequality

OpenAI, *Adelic comparison for tensors and Hodge filtrations*,
§A10, Proposition A.12. The ground field need not be totally
complex if the stationary comparison law is given. Use the
usual normalization at primes above two.
-/

namespace ZilberPink.Spectrum.Phase
open Adelic Tensor MeasureTheory Filter
open scoped Topology
noncomputable section
variable {K : Type*} [Field K] [NumberField K] [Scaling K]
    {W : Config ℂ → ℝ} {F : ModularFamily K W} {τ : ℝ}
    [MeasurableSpace (Evaluation F τ)] [BorelSpace (Evaluation F τ)]
    (μ : ProbabilityMeasure (Evaluation F τ))
    (ht : 0 < τ) (hw : ∀ C, 0 ≤ W C) (hd : ∀ a b, W (Config.pair a b) = dist a b)
    (h₂ : TwoWeights K)
    (hp : ∀ C X, 0 ≤ bridgeSum μ C X)
    (hs : ∀ a, Measure.map (shift F hw hd τ a) (μ : Measure (Evaluation F τ)) = μ)
    {ι : Type} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    (X : Regular ι K) (s : ι → Option Bool) (x : ι → ℂ) {g : ℝ} (hg : 0 < g)
    {d : ℕ} (hdim : ∀ b, ∏ i, sideDim X s b i = d)

include ht hw hd h₂ hp hs hg hdim in
private theorem padded_limit (ha : ∀ b, ∃ i, s i = some b) :
    2 * F.prices (Config.of (separate s x g)) (ofRaw X.val) ≤
      gross μ (Config.of x) X.val + Real.log d / Real.log 2 * exchangeCost g τ := by
  have hl := ((padCount_limit X s hdim).mul_const (exchangeCost g τ)).const_add (gross μ (Config.of x) X.val)
  refine ge_of_tendsto hl (Eventually.of_forall fun n => ?_)
  obtain ⟨Y,p,hy,ha',hH⟩ := pad_prices μ ht hw hd X s x g ha n
  have hm := fixed_bits μ ht hw hd h₂ hg hp hs (pairLeg X s n) p Y hy
  rw [ha'] at hm
  have hn : (0:ℝ) < n+1 := by positivity
  apply le_of_mul_le_mul_left _ hn
  rw [mul_add,← mul_assoc ((n:ℝ)+1) _ (exchangeCost g τ),mul_div_cancel₀ _ hn.ne']
  linarith only [hm,hH]

omit [NumberField K] [Scaling K] [Nontrivial ι] [DecidableEq ι] in
include hdim in
private theorem empty_side (b : Bool) (h : ∀ i, s i ≠ some b) : d = 1 := by
  haveI : IsEmpty (Side s b) := ⟨fun i => h i i.property⟩
  simpa using (hdim b).symm

include ht hw hd h₂ hp hs hg hdim in
theorem bridge :
    BridgeAt μ (Config.of x) X (F.prices (Config.of (separate s x g)) (ofRaw X.val)) g (Real.log d) := by
  classical
  by_cases ha : ∀ b, ∃ i, s i = some b
  · have hb := padded_limit μ ht hw hd h₂ hp hs X s x hg hdim ha
    have he : Real.log d / Real.log 2 * exchangeCost g τ = (4*g-τ/2)*Real.log d +
        g*(Real.log d/Real.log 2)*Real.log (Real.cosh (τ*Real.log 2/g)) := by
      have h : 0 < Real.log 2 := by positivity
      unfold exchangeCost
      field_simp
    rw [gross_eq μ (Config.of x) X h₂.weight,he] at hb
    unfold BridgeAt
    linarith only [hb]
  push Not at ha
  obtain ⟨b,hb⟩ := ha
  have hd' := empty_side X s hdim b hb
  have he : F.prices (Config.of (separate s x g)) (ofRaw X.val) = F.prices (Config.of x) (ofRaw X.val) := by
    apply unit_positions hw hd
    intro i
    cases hi : s i with
    | none => exact .inl (by simp [separate,hi])
    | some c =>
      right
      let j : Side s c := ⟨i,hi⟩
      have hu := Finset.dvd_prod_of_mem (sideDim X s c) (Finset.mem_univ j)
      rw [hdim,hd'] at hu
      exact Nat.dvd_one.mp hu
  simpa [BridgeAt,he,hd'] using hp (Config.of x) X

end
end ZilberPink.Spectrum.Phase

/-!
## One stationary law for all bridge inequalities

Choose the law before the tensors, the displacement and the
partition into left, right and stationary indices.
-/

namespace ZilberPink.Spectrum.Adelic
open NumberField Tensor MeasureTheory
noncomputable section
variable {K : Type*} [Field K] [NumberField K] [Scaling K]
    {W : Config ℂ → ℝ} {F : ModularFamily K W} {τ : ℝ}

def AllBridges [MeasurableSpace (Evaluation F τ)] (μ : ProbabilityMeasure (Evaluation F τ)) : Prop :=
  ∀ (C : Config ℂ) (X : Regular C.leg K) (s : C.leg → Option Bool) (d : ℕ),
    (∀ b, ∏ i, Phase.sideDim X s b i = d) → ∀ g, 0 < g →
      BridgeAt μ C X (F.prices (Config.of (Phase.separate s C.point g)) (ofRaw X.val)) g (Real.log d)

/-- The rational scaling satisfies the two normalization conditions. -/
theorem stationary_bridges [IsTotallyComplex K] (F : ModularFamily K W)
    (hw : ∀ C, 0 ≤ W C) (hd : ∀ a b, W (Config.pair a b) = dist a b)
    (hm : F.IsMinimal) (ht : 0 < τ) (h₂ : Phase.TwoWeights K) :
    letI := borel (Evaluation F τ)
    ∃ μ : ProbabilityMeasure (Evaluation F τ), (μ : Measure (Evaluation F τ)).Regular ∧
      (∀ a, Measure.map (shift F hw hd τ a) (μ : Measure (Evaluation F τ)) = μ) ∧
      (∀ (C : Config ℂ) (X : Regular C.leg K),
        Summable (contribution F τ μ C X) ∧ 0 ≤ ∑' v, contribution F τ μ C X v) ∧
      AllBridges μ := by
  borelize (Evaluation F τ)
  obtain ⟨μ,hr,hs,hp⟩ := stationary_prices F hw hd τ hm ht
  refine ⟨μ,hr,hs,hp,fun C X s d hdim g hg => ?_⟩
  exact Phase.bridge μ ht hw hd h₂ (fun D Y => bridgeSum_nonneg μ D Y (hp D Y).1 (hp D Y).2)
    hs X s C.point hg hdim

end
end ZilberPink.Spectrum.Adelic
