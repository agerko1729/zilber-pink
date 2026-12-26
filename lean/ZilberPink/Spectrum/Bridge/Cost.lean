import ZilberPink.Spectrum.Adelic.Product
import ZilberPink.ThermalChain

/-!
# The partial sum in the bridge inequality

OpenAI, *Adelic comparison for tensors and Hodge filtrations*,
§A10, Proposition A.12 uses the expected log prices at infinity
and above two, and only the log norms elsewhere. Subtract the
gaps at the designated places from the total height to write
this partial comparison without an infinite set difference.
-/

namespace ZilberPink.Spectrum.Adelic
open NumberField Tensor MeasureTheory
noncomputable section
variable {K : Type*} [Field K] [NumberField K] [Scaling K]
    {W : Config ℂ → ℝ} {F : ModularFamily K W} {τ : ℝ}
    [MeasurableSpace (Evaluation F τ)] [BorelSpace (Evaluation F τ)]
    (μ : ProbabilityMeasure (Evaluation F τ)) (C : Config ℂ) (X : Regular C.leg K)

def bridgeSum : ℝ := τ * Scaled.logHeight X -
  ∑ v ∈ Finset.univ.disjSum (above K Nat.prime_two), weightedGap F τ μ C X v

theorem bridgeSum_nonneg (hs : Summable (contribution F τ μ C X))
    (hp : 0 ≤ ∑' v, contribution F τ μ C X v) : 0 ≤ bridgeSum μ C X := by
  obtain ⟨ha,hb⟩ := weightedGap_bound F τ μ C X hs hp
  exact sub_nonneg.mpr ((ha.sum_le_tsum _ (fun v _ => weightedGap_nonneg F τ μ C X v)).trans hb)

def finiteHeight {ι : Type} [Fintype ι] [DecidableEq ι] (T : Raw ι K) : ℝ :=
  ∑' w : FinitePlace K, Scaled.weight (.inr w) * Real.log ((Scaled.placesNorm (.inr w)).norm T)

theorem bridgeSum_eq :
    bridgeSum μ C X = (∑ v : InfinitePlace K, contribution F τ μ C X (.inl v)) +
      τ * finiteHeight X.val - ∑ v ∈ above K Nat.prime_two, weightedGap F τ μ C X (.inr v) := by
  let n (v : Places K) := Scaled.weight v * Real.log ((Scaled.placesNorm v).norm X.val)
  have hs : Summable n := Scaled.summable_weighted_log_norm X
  have ha : HasSum (n ∘ Sum.inl) (∑ v : InfinitePlace K, n (.inl v)) := hasSum_fintype _
  have hf : HasSum (n ∘ Sum.inr) (finiteHeight X.val) := (hs.comp_injective Sum.inr_injective).hasSum
  have he : Scaled.logHeight X = (∑ v : InfinitePlace K, n (.inl v)) + finiteHeight X.val :=
    (ha.sum hf).tsum_eq
  have hg : (∑ v : InfinitePlace K, weightedGap F τ μ C X (.inl v)) =
      τ * (∑ v : InfinitePlace K, n (.inl v)) - ∑ v : InfinitePlace K, contribution F τ μ C X (.inl v) := by
    rw [Finset.mul_sum,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun v _ => weightedGap_eq F τ μ C X (.inl v))
  rw [bridgeSum,Finset.sum_disjSum,he,hg]
  ring

theorem bridgeSum_le :
    bridgeSum μ C X ≤ (∑ v : InfinitePlace K, contribution F τ μ C X (.inl v)) +
      τ * finiteHeight X.val := by
  rw [bridgeSum_eq]
  exact sub_le_self _ (Finset.sum_nonneg fun v _ => weightedGap_nonneg F τ μ C X (.inr v))

/-- The inequality to be shown for a displacement of distance
`g` on each side, with log dimension `L` on each side. -/
def BridgeAt (shifted g L : ℝ) : Prop :=
  τ/2*L - 2*(F.prices C (ofRaw X.val) + 2*g*L - shifted) -
    g*(L/Real.log 2)*Real.log (Real.cosh (τ*Real.log 2/g)) ≤ bridgeSum μ C X

omit [BorelSpace (Evaluation F τ)] in
theorem BridgeAt.quadratic {H g L : ℝ} (h : BridgeAt μ C X H g L) (hg : 0 < g) (hL : 0 ≤ L) :
    τ/2*L - 2*(F.prices C (ofRaw X.val) + 2*g*L - H) -
      Real.log 2/(2*g)*τ^2*L ≤ bridgeSum μ C X :=
  (sub_le_sub_left (Thermal.loss_le g τ L hg hL) _).trans h

end
end ZilberPink.Spectrum.Adelic

/-!
## Cost of a bit match in the bridge comparison

For §A10 of OpenAI, *Adelic comparison for tensors and Hodge
filtrations*, combine the expected log prices at infinity and
above two with the weighted log norms elsewhere. These costs
add on tensor products. The partial product inequality gives
a lower bound by twice the geometric price.
-/

namespace ZilberPink.Spectrum.Adelic
open NumberField Tensor MeasureTheory
noncomputable section
variable {K : Type*} [Field K] [NumberField K] [Scaling K]
    {W : Config ℂ → ℝ} {F : ModularFamily K W} {τ : ℝ}
    [MeasurableSpace (Evaluation F τ)] [BorelSpace (Evaluation F τ)]
    (μ : ProbabilityMeasure (Evaluation F τ))

abbrev measuredPlaces (K : Type*) [Field K] [NumberField K] : Finset (Places K) :=
  Finset.univ.disjSum (above K Nat.prime_two)

def rate (C : Config ℂ) (X : Raw C.leg K) (v : Places K) : ℝ := by
  classical
  exact if v ∈ measuredPlaces K then
    ∫ u, Real.log (u.price C v X) ∂(μ : Measure (Evaluation F τ))
  else τ * Real.log ((Scaled.placesNorm v).norm X)

def gross (C : Config ℂ) (X : Raw C.leg K) := ∑' v, Scaled.weight v * rate μ C X v

variable (C : Config ℂ) (X : Regular C.leg K)

omit [BorelSpace (Evaluation F τ)] in
theorem rate_summable : Summable (fun v => Scaled.weight v * rate μ C X.val v) := by
  classical
  obtain ⟨s,hs⟩ := Scaled.log_norm_support X
  refine summable_of_ne_finset_zero (s:=measuredPlaces K ∪ s) fun v hv => ?_
  rw [Finset.mem_union,not_or] at hv
  rw [rate,if_neg hv.1,hs v hv.2,mul_zero,mul_zero]

theorem gross_eq (hw : ∑ v ∈ above K Nat.prime_two, Scaled.weight (.inr v) = 1) :
    gross μ C X.val = 2 * F.prices C (ofRaw X.val) + bridgeSum μ C X := by
  classical
  have ha : ∑ v ∈ measuredPlaces K, Scaled.weight v = 2 := by
    have h : ∑ v : InfinitePlace K, Scaled.weight (.inl v) = 1 := by
      simpa only [atInfinity, Finset.sum_disjSum, Finset.sum_empty, add_zero] using Scaled.sum_weight_atInfinity K
    rw [measuredPlaces,Finset.sum_disjSum,h,hw]
    norm_num
  let f (v : Places K) := Scaled.weight v * rate μ C X.val v
  let n (v : Places K) := Scaled.weight v * Real.log ((Scaled.placesNorm v).norm X.val)
  have hn := (Scaled.summable_weighted_log_norm X).hasSum.mul_left τ
  have he : HasSum (fun v => f v - τ * n v) (gross μ C X.val - τ * Scaled.logHeight X) :=
    (rate_summable μ C X).hasSum.sub hn
  have hs : gross μ C X.val - τ * Scaled.logHeight X =
      ∑ v ∈ measuredPlaces K, (Scaled.weight v * F.prices C (ofRaw X.val) - weightedGap F τ μ C X v) := by
    rw [← he.tsum_eq,tsum_eq_sum (s:=measuredPlaces K) (fun v hv => by unfold f n; rw [rate,if_neg hv]; ring)]
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [weightedGap_eq]
    unfold f n contribution
    rw [rate,if_pos hv]
    unfold Evaluation.price
    ring
  rw [Finset.sum_sub_distrib,← Finset.sum_mul,ha] at hs
  unfold bridgeSum
  unfold measuredPlaces at hs
  linarith only [hs]

end
end ZilberPink.Spectrum.Adelic

namespace ZilberPink.Spectrum.Adelic
open NumberField Tensor MeasureTheory
noncomputable section
variable {K : Type*} [Field K] [NumberField K] [Scaling K]
    {W : Config ℂ → ℝ} {F : ModularFamily K W} {τ : ℝ}
    [MeasurableSpace (Evaluation F τ)] [BorelSpace (Evaluation F τ)]
    (μ : ProbabilityMeasure (Evaluation F τ))

variable (C : Config ℂ) (X Y : Regular C.leg K) (a b : ℝ)

theorem gross_le_of_costs (ht : 0 ≤ τ) (hw : ∑ v ∈ above K Nat.prime_two, Scaled.weight (.inr v) = 1)
    (hi : ∀ (v : InfinitePlace K) (u : Evaluation F τ),
      Real.log (u.price C (.inl v) Y.val) ≤ Real.log (u.price C (.inl v) X.val) + a)
    (hd : ∀ v ∈ above K Nat.prime_two, ∀ u : Evaluation F τ,
      Real.log (u.price C (.inr v) Y.val) ≤ Real.log (u.price C (.inr v) X.val) + b)
    (hf : ∀ w ∉ above K Nat.prime_two,
      (Scaled.placesNorm (.inr w)).norm Y.val ≤ (Scaled.placesNorm (.inr w)).norm X.val) :
    gross μ C Y.val ≤ gross μ C X.val + (a+b) := by
  classical
  let q : Places K → ℝ := Sum.elim (fun _ => a) (fun _ => b)
  let f (v : Places K) := if v ∈ measuredPlaces K then Scaled.weight v * q v else 0
  have ho : ∑ v : InfinitePlace K, Scaled.weight (.inl v) = 1 := by
    simpa only [atInfinity, Finset.sum_disjSum, Finset.sum_empty, add_zero] using Scaled.sum_weight_atInfinity K
  have he : HasSum f (a+b) := by
    have h : HasSum f (∑ v ∈ measuredPlaces K, f v) := hasSum_sum_of_ne_finset_zero (s:=measuredPlaces K) (f:=f) fun v hv => if_neg hv
    have e : ∑ v ∈ measuredPlaces K, f v = a+b := by
      rw [show (∑ v ∈ measuredPlaces K, f v) = ∑ v ∈ measuredPlaces K, Scaled.weight v * q v from
        Finset.sum_congr rfl fun v hv => if_pos hv,measuredPlaces,Finset.sum_disjSum]
      simp only [q,Sum.elim_inl,Sum.elim_inr,← Finset.sum_mul,ho,hw,one_mul]
    rwa [e] at h
  refine hasSum_le (fun v => ?_) (rate_summable μ C Y).hasSum ((rate_summable μ C X).hasSum.add he)
  by_cases hv : v ∈ measuredPlaces K
  · rw [show f v = _ from if_pos hv,← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (Scaled.weight_pos v).le
    simp only [rate,if_pos hv,Evaluation.price]
    have h := integral_mono (log_integrable F τ μ C Y v)
      ((log_integrable F τ μ C X v).add (integrable_const (q v))) (fun u => by
        cases v with
        | inl w => exact hi w u
        | inr w => exact hd w (by simpa [measuredPlaces] using hv) u)
    rw [integral_add' (log_integrable F τ μ C X v) (integrable_const (q v)),integral_const,probReal_univ,one_smul] at h
    exact h
  simp only [f,rate,if_neg hv,add_zero]
  cases v with
  | inl w => simp [measuredPlaces] at hv
  | inr w =>
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ ht) (Scaled.weight_pos _).le
    exact Real.log_le_log (((Scaled.placesNorm _).pos _).mpr Y.property) (hf w (by simpa [measuredPlaces] using hv))

end
end ZilberPink.Spectrum.Adelic

namespace ZilberPink.Spectrum.Adelic
open NumberField Tensor MeasureTheory
noncomputable section
variable {K : Type*} [Field K] [NumberField K] [Scaling K]
    {W : Config ℂ → ℝ} {F : ModularFamily K W} {τ : ℝ}
    [MeasurableSpace (Evaluation F τ)] [BorelSpace (Evaluation F τ)]
    (μ : ProbabilityMeasure (Evaluation F τ))

variable (ht : 0 < τ) (C : Config ℂ)
include ht

theorem gross_times (X Y : Regular C.leg K) :
    gross μ C (X.val.times Y.val) = gross μ C X.val + gross μ C Y.val := by
  classical
  unfold gross
  rw [← (rate_summable μ C X).tsum_add (rate_summable μ C Y)]
  refine tsum_congr fun v => ?_
  rw [← mul_add]
  apply congrArg
  unfold rate
  split
  · have he (u : Evaluation F τ) :
        Real.log (u.price C v (X.val.times Y.val)) =
          Real.log (u.price C v X.val) + Real.log (u.price C v Y.val) := by
      unfold Evaluation.price
      rw [u.times ht,Real.log_mul (Point.positive F τ u.val C v X).ne' (Point.positive F τ u.val C v Y).ne']
    simp_rw [he]
    exact integral_add (log_integrable F τ μ C X v) (log_integrable F τ μ C Y v)
  let N := Scaled.placesNorm (ι:=C.leg) v
  rw [LocalNorm.times,Real.log_mul ((N.pos X.val).mpr X.property).ne' ((N.pos Y.val).mpr Y.property).ne',
    mul_add]

omit [BorelSpace (Evaluation F τ)] in
theorem gross_one : gross μ C .one = 0 := by
  classical
  have hz (v : Places K) : rate μ C .one v = 0 := by
    unfold rate
    split
    · simp only [Evaluation.price,Evaluation.one _ ht,Real.log_one,integral_zero]
    rw [LocalNorm.one,Real.log_one,mul_zero]
  simp only [gross,hz,mul_zero,tsum_zero]

omit [BorelSpace (Evaluation F τ)] in
theorem gross_place {D : Config ℂ} (f : D.leg → C.leg) (hf : D.point = C.point ∘ f) (X : Raw D.leg K) :
    gross μ D X = gross μ C (Raw.merge f X) := by
  classical
  unfold gross
  refine tsum_congr fun v => ?_
  unfold rate
  split
  · simp_rw [Evaluation.price,Evaluation.place _ ht f hf]
  rw [Square.merge_norm]

omit [BorelSpace (Evaluation F τ)] in
theorem gross_relabel {X Y : Raw C.leg K} (h : X.Relabel Y) : gross μ C X = gross μ C Y := by
  classical
  unfold gross
  refine tsum_congr fun v => ?_
  unfold rate
  split
  · simp_rw [Evaluation.price,Evaluation.relabel _ ht C v h]
  rw [h.elim ((Scaled.placesNorm v).reindex _ _)]

theorem gross_power (X : Regular C.leg K) (n : ℕ) :
    gross μ C (X.val.power n) = (n:ℝ) * gross μ C X.val := by
  induction n with
  | zero => rw [gross_relabel μ ht C (Raw.Relabel.power_zero _),gross_one μ ht,Nat.cast_zero,zero_mul]
  | succ n ih =>
    rw [gross_relabel μ ht C (Raw.Relabel.power_succ _ _)]
    change gross μ C ((X.power n).val.times X.val) = _
    rw [gross_times μ ht C (X.power n) X]
    change gross μ C (X.val.power n) + gross μ C X.val = _
    rw [ih,Nat.cast_succ,add_mul,one_mul]

omit ht in
theorem gross_shift (hw : ∀ C, 0 ≤ W C) (hd : ∀ a b, W (Config.pair a b) = dist a b) (a : ℂ)
    (hs : Measure.map (shift F hw hd τ a) (μ : Measure (Evaluation F τ)) = μ) (X : Regular C.leg K) :
    gross μ (C.move (· + a)) X.val = gross μ C X.val := by
  classical
  unfold gross
  refine tsum_congr fun v => ?_
  apply congrArg
  unfold rate
  split
  · have h := log_integrable F τ μ C X v
    have hm : AEStronglyMeasurable (fun z : Evaluation F τ => Real.log (z.val.val C v X.val))
        (Measure.map (shift F hw hd τ a) (μ : Measure (Evaluation F τ))) := by rw [hs]; exact h.1
    have he := integral_map (shift_continuous F hw hd τ a).aemeasurable hm
    rw [hs] at he
    exact he.symm
  rfl

end
end ZilberPink.Spectrum.Adelic

/-!
## Changing to bit coordinates

Coordinate inclusions with zero padding preserve the cost
used in the bridge. Projection back gives the required
lower bound on the geometric price.
-/

namespace ZilberPink.Spectrum.Adelic
open Tensor Local MeasureTheory
noncomputable section
variable {K : Type*} [Field K] [NumberField K] [Scaling K]
    {W : Config ℂ → ℝ} {F : ModularFamily K W} {τ : ℝ}

open private Evaluation.inherit_eq from ZilberPink.Spectrum.Adelic.Rules in
open private Local.pad_merged from ZilberPink.Spectrum.Local.Alphabets in
theorem Evaluation.padded (U : Evaluation F τ) (ht : 0 < τ)
    (C : Config ℂ) (v : Places K) (A B : Raw C.leg K) (e : ∀ i, A.site i ↪ B.site i)
    (he : ∀ x, A.val x = B.val (indices A B e x)) (hs : Supported A B e) :
    U.price C v A = U.price C v B := by
  refine Evaluation.inherit_eq U C (continuous_coordinate C v A) (continuous_coordinate C v B) ?_
  intro c ψ f hf u hu
  rw [hu C _ hf,hu C _ hf]
  exact congrArg (· ^ (c.w+τ))
    (Local.pad_merged c.eval c.mono (c.q_pos τ ht) (c.q_lt τ ht).le v (ψ v) f A B e he hs)

variable [MeasurableSpace (Evaluation F τ)] (μ : ProbabilityMeasure (Evaluation F τ))

theorem gross_padded (ht : 0 < τ) (C : Config ℂ) (A B : Raw C.leg K)
    (e : ∀ i, A.site i ↪ B.site i) (he : ∀ x, A.val x = B.val (indices A B e x)) (hs : Supported A B e) :
    gross μ C A = gross μ C B := by
  classical
  unfold gross
  refine tsum_congr fun v => ?_
  unfold rate
  split
  · simp_rw [Evaluation.padded _ ht C v A B e he hs]
  rw [le_antisymm ((extracts_places v).le A B e he) ((extracts_places v).ge A B e he hs)]

omit [Scaling K] in
theorem geometric_power (C : Config ℂ) (A : Raw C.leg K) (n : ℕ) :
    F.prices C (ofRaw (A.power n)) = (n:ℝ) * F.prices C (ofRaw A) := by
  change W C * Real.log (F.eval C _) = (n:ℝ) * (W C * Real.log (F.eval C _))
  rw [Tensor.power,map_pow,Real.log_pow,mul_left_comm]

omit [Scaling K] in
theorem geometric_take (hw : ∀ C, 0 ≤ W C) (C : Config ℂ) (A : Regular C.leg K) (B : Raw C.leg K)
    (e : ∀ i, A.val.site i ↪ B.site i) (he : ∀ x, A.val.val x = B.val (indices _ _ e x)) :
    F.prices C (ofRaw A.val) ≤ F.prices C (ofRaw B) := by
  have hp : 0 < F.eval C (ofRaw A.val) := zero_lt_one.trans_le
    (by simpa using F.mono C _ _ (blocked_of_le (bounded.one ((nonzero_iff _).mpr A.property))))
  have hr := Raw.restr_of_val (A:=A.val) (B:=B) (fun i => e i) he
  exact mul_le_mul_of_nonneg_left (Real.log_le_log hp (F.mono C _ _ (blocked_of_le (restricts.mpr hr)))) (hw C)

end
end ZilberPink.Spectrum.Adelic
