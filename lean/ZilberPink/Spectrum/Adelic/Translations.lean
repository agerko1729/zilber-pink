import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Analysis.SpecificLimits.Basic
import ZilberPink.Spectrum.Adelic.Charts

/-!
# A stationary law preserving moment inequalities

For the translation argument in §A9 of OpenAI's *Adelic comparison
for tensors and Hodge filtrations*, use compactness of probability
measures. Add one symmetry at a time by Cesàro averaging. Passage
from finite lists to all symmetries and regularization require no
metrizability of the underlying compact Hausdorff space.
-/

namespace ZilberPink.Spectrum.Stationary
open MeasureTheory Filter
open scoped Topology ENNReal
noncomputable section
variable {X A I : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X]

private def mean (μ : ProbabilityMeasure X) (g : X → ℝ) := ∫ x, g x ∂(μ : Measure X)

private theorem limit_means {J : Type*} (U : Ultrafilter J) (v : J → ProbabilityMeasure X) :
    ∃ μ : ProbabilityMeasure X, ∀ g : X → ℝ, Continuous g →
      Tendsto (fun j => mean (v j) g) U (𝓝 (mean μ g)) := by
  obtain ⟨μ,_,hμ⟩ := isCompact_univ.ultrafilter_le_nhds' (U.map v) Filter.univ_mem
  exact ⟨μ,fun g hg => (ProbabilityMeasure.continuous_integral_continuousMap
    (⟨g,hg⟩ : C(X,ℝ))).continuousAt.tendsto.comp hμ⟩

omit [T2Space X] in
private theorem average (v : ℕ → ProbabilityMeasure X) (n : ℕ) :
    ∃ μ : ProbabilityMeasure X, ∀ g : X → ℝ, Continuous g →
      mean μ g = (∑ i ∈ Finset.range (n+1), mean (v i) g) / ((n:ℝ)+1) := by
  let M := (↑(n+1):ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.range (n+1), (v i : Measure X)
  have h : IsProbabilityMeasure M := by
    constructor
    simp only [M, Measure.smul_apply, Measure.finsetSum_apply, measure_univ,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (by positivity) (by simp)
  refine ⟨⟨M,h⟩,fun g hg => ?_⟩
  have hi (i : ℕ) : Integrable g (v i : Measure X) :=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change (∫ x, g x ∂M) = _
  unfold M mean
  rw [integral_smul_measure, integral_finsetSum_measure (fun i _ => hi i),
    ENNReal.toReal_inv, ENNReal.toReal_natCast, Nat.cast_add_one, smul_eq_mul, inv_mul_eq_div]

variable (t : A → X → X) (p : I → X → ℝ)

private def Good (s : Finset A) (μ : ProbabilityMeasure X) : Prop :=
  (∀ i, 0 ≤ mean μ (p i)) ∧ ∀ a ∈ s, ∀ g : X → ℝ, Continuous g → mean μ (g ∘ t a) = mean μ g

variable (ht : ∀ a, Continuous (t a)) (hp : ∀ i, Continuous (p i))
  (hc : ∀ a b, Function.Commute (t a) (t b))
  (hs : ∀ i a, ∃ j, p i ∘ t a = p j)
include ht hp hc hs

omit [CompactSpace X] [T2Space X] in
private theorem good_map {s : Finset A} {μ : ProbabilityMeasure X} (hμ : Good t p s μ) (b : A) :
    Good t p s (μ.map (ht b).aemeasurable) := by
  have he (g : X → ℝ) (hg : Continuous g) :
      mean (μ.map (ht b).aemeasurable) g = mean μ (g ∘ t b) :=
    integral_map (ht b).aemeasurable hg.aestronglyMeasurable
  constructor
  · intro i
    obtain ⟨j,hj⟩ := hs i b
    rw [he _ (hp i), hj]
    exact hμ.1 j
  intro a ha g hg
  rw [he _ (hg.comp (ht a)), he g hg,
    show (g ∘ t a) ∘ t b = (g ∘ t b) ∘ t a from funext fun x => congrArg g (hc a b x)]
  exact hμ.2 a ha _ (hg.comp (ht b))

/-- Average successive images under one more map. The moment
constraints and all previous symmetries survive each step. -/
private theorem good_insert [DecidableEq A] {s : Finset A}
    {μ : ProbabilityMeasure X} (hμ : Good t p s μ) (a : A) :
    ∃ ν, Good t p (insert a s) ν := by
  let f (ν : ProbabilityMeasure X) := ν.map (ht a).aemeasurable
  let v (n : ℕ) := f^[n] μ
  have hv (n : ℕ) : v (n+1) = f (v n) := Function.iterate_succ_apply' _ _ _
  have hgood (n : ℕ) : Good t p s (v n) := by
    induction n with
    | zero => exact hμ
    | succ n ih => rw [hv]; exact good_map t p ht hp hc hs ih a
  choose w hw using average v
  have hmean (n : ℕ) : Good t p s (w n) := by
    constructor
    · intro i
      rw [hw _ _ (hp i)]
      exact div_nonneg (Finset.sum_nonneg fun j _ => (hgood j).1 i) (by positivity)
    intro b hb g hg
    rw [hw _ _ (hg.comp (ht b)),hw _ _ hg]
    exact congrArg (· / _) (Finset.sum_congr rfl fun j _ => (hgood j).2 b hb g hg)
  let U := Ultrafilter.of (atTop : Filter ℕ)
  obtain ⟨ν,hν⟩ := limit_means U w
  obtain ⟨ρ,hρ⟩ := limit_means U (fun n => v (n+1))
  refine ⟨ν,fun i => ge_of_tendsto (hν _ (hp i)) (.of_forall fun n => (hmean n).1 i),?_⟩
  intro b hb g hg
  rcases Finset.mem_insert.mp hb with eq | hb
  swap
  · exact tendsto_nhds_unique_of_eventuallyEq (hν _ (hg.comp (ht b))) (hν _ hg)
      (.of_forall fun n => (hmean n).2 b hb g hg)
  subst b
  have hshift (j : ℕ) : mean (v j) (g ∘ t a) = mean (v (j+1)) g := by
    rw [hv]
    exact (integral_map (ht a).aemeasurable hg.aestronglyMeasurable).symm
  have he (n : ℕ) : mean (w n) (g ∘ t a) - mean (w n) g =
      (mean (v (n+1)) g - mean (v 0) g) * (1/((n:ℝ)+1)) := by
    rw [hw _ _ (hg.comp (ht a)),hw _ _ hg, ← sub_div, ← Finset.sum_sub_distrib]
    simp_rw [hshift]
    rw [Finset.sum_range_sub (fun j => mean (v j) g), mul_one_div]
  have hzero : Tendsto (fun n : ℕ => 1 / ((n:ℝ)+1)) U (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.mono_left (Ultrafilter.of_le _)
  have hlim := ((hρ g hg).sub_const (mean (v 0) g)).mul hzero
  rw [mul_zero] at hlim
  exact sub_eq_zero.mp (tendsto_nhds_unique_of_eventuallyEq
    ((hν _ (hg.comp (ht a))).sub (hν g hg)) hlim (.of_forall he))

/-- A probability measure satisfying the moments and invariant
on all continuous real test functions. -/
theorem exists_integrals (μ : ProbabilityMeasure X)
    (hμ : ∀ i, 0 ≤ ∫ x, p i x ∂(μ : Measure X)) :
    ∃ ν : ProbabilityMeasure X, (∀ i, 0 ≤ ∫ x, p i x ∂(ν : Measure X)) ∧
      ∀ a (g : X → ℝ), Continuous g → (∫ x, g (t a x) ∂(ν : Measure X)) = ∫ x, g x ∂(ν : Measure X) := by
  classical
  have he (s : Finset A) : ∃ ν, Good t p s ν := by
    induction s using Finset.induction_on with
    | empty => exact ⟨μ,hμ,by simp⟩
    | insert a s _ ih =>
      obtain ⟨ν,hν⟩ := ih
      exact good_insert t p ht hp hc hs hν a
  choose v hv using he
  let U := Ultrafilter.of (atTop : Filter (Finset A))
  obtain ⟨ν,hν⟩ := limit_means U v
  refine ⟨ν,fun i => ge_of_tendsto (hν _ (hp i)) (.of_forall fun s => (hv s).1 i),?_⟩
  intro a g hg
  refine tendsto_nhds_unique_of_eventuallyEq (hν _ (hg.comp (ht a))) (hν _ hg) ?_
  filter_upwards [(eventually_ge_atTop ({a}:Finset A)).filter_mono (Ultrafilter.of_le _)] with s hs
  exact (hv s).2 a (hs (Finset.mem_singleton_self _)) g hg

/-- A regular stationary law preserving all the moment bounds.
No symmetry is required to be invertible. -/
theorem exists_law (μ : ProbabilityMeasure X)
    (hμ : ∀ i, 0 ≤ ∫ x, p i x ∂(μ : Measure X)) :
    ∃ ν : ProbabilityMeasure X, (ν : Measure X).Regular ∧
      (∀ i, 0 ≤ ∫ x, p i x ∂(ν : Measure X)) ∧
      (∀ a (g : X → ℝ), Continuous g → (∫ x, g (t a x) ∂(ν : Measure X)) = ∫ x, g x ∂(ν : Measure X)) ∧
      ∀ a, Measure.map (t a) (ν : Measure X) = (ν : Measure X) := by
  obtain ⟨v,hv,hi⟩ := exists_integrals t p ht hp hc hs μ hμ
  obtain ⟨M,hr,hfin,he⟩ := Measure.exists_regular_eq_of_compactSpace (v : Measure X)
  haveI := hr
  haveI := hfin
  have hm (g : X → ℝ) (hg : Continuous g) :
      (∫ x, g x ∂(v : Measure X)) = ∫ x, g x ∂M :=
    he (BoundedContinuousFunction.mkOfCompact ⟨g,hg⟩)
  have hprob : IsProbabilityMeasure M := by
    apply isProbabilityMeasure_iff_real.mpr
    simpa using (hm (fun _ => 1) continuous_const).symm
  have hsym (a : A) (g : X → ℝ) (hg : Continuous g) :
      (∫ x, g (t a x) ∂M) = ∫ x, g x ∂M :=
    (hm _ (hg.comp (ht a))).symm.trans ((hi a g hg).trans (hm _ hg))
  refine ⟨⟨M,hprob⟩,hr,fun i => (hv i).trans_eq (hm _ (hp i)),hsym,fun a => ?_⟩
  change Measure.map (t a) M = M
  haveI : (Measure.map (t a) M).InnerRegular := Measure.InnerRegular.map_of_continuous (ht a)
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro g
  exact (integral_map (ht a).aemeasurable g.continuous.aestronglyMeasurable).trans (hsym a g g.continuous)

end
end ZilberPink.Spectrum.Stationary

/-!
## Translating a system of local prices

In §A9 of OpenAI, *Adelic comparison for tensors and Hodge
filtrations*, translation acts on functionals by shifting all
input positions. A chart covering the shifted positions moves
back by the opposite translation, keeping its local characters.
-/

namespace ZilberPink.Spectrum.Adelic
noncomputable section
variable {K : Type*} [Field K] [NumberField K] [Scaling K]
  {W : Config ℂ → ℝ} (F : ModularFamily K W)
  (hw : ∀ C, 0 ≤ W C) (hd : ∀ a b, W (Config.pair a b) = dist a b) (τ : ℝ)

private def shiftPoint (a : ℂ) (U : Point F τ) : Point F τ :=
  ⟨fun D v T => U.val (D.move (· + a)) v T, by
    intro D v T
    obtain ⟨h,h',h''⟩ := U.property (D.move (· + a)) v T
    refine ⟨h,?_,h''⟩
    unfold ceiling at h' ⊢
    rwa [F.translate hw hd D (Tensor.ofRaw T) a] at h'⟩

private theorem point_continuous (a : ℂ) : Continuous (shiftPoint F hw hd τ a) := by
  apply Continuous.subtype_mk
  exact continuous_pi fun D => (continuous_apply (D.move (· + a))).comp continuous_subtype_val

private theorem shift_local (a : ℂ) (s : Finset ℂ) :
    Set.MapsTo (shiftPoint F hw hd τ a) (localPoints F τ (s.image (· + a))) (localPoints F τ s) := by
  rintro U ⟨c,ψ,hc,hψ,hu⟩
  let c' : Chart F :=
    { c with
      frame := c.frame.move (· + -a)
      distinct := fun i j h => c.distinct (add_right_cancel h)
      price := fun t => (F.translate hw hd c.frame t (-a)).trans (c.price t) }
  refine ⟨c',ψ,?_,hψ,?_⟩
  · intro x hx
    obtain ⟨i,hi⟩ := hc (x+a) (Finset.mem_image_of_mem _ hx)
    refine ⟨i,?_⟩
    change c.frame.point i + -a = x
    rw [hi,add_neg_cancel_right]
  intro D p h v T
  apply hu (D.move (· + a)) p _ v T
  funext i
  change D.point i + a = c.frame.point (p i)
  rw [show D.point i = c.frame.point (p i) + -a from congrFun h i, neg_add_cancel_right]

/-- Translate every input before evaluating it. -/
def shift (a : ℂ) (U : Evaluation F τ) : Evaluation F τ :=
  ⟨shiftPoint F hw hd τ a U.val, Set.mem_iInter.mpr fun s =>
    (shift_local F hw hd τ a s).closure (point_continuous F hw hd τ a)
      (Set.mem_iInter.mp U.property (s.image (· + a)))⟩

theorem shift_eq (a : ℂ) (U : Evaluation F τ) (D : Config ℂ) (v : Places K) (T : Raw D.leg K) :
    (shift F hw hd τ a U).val.val D v T = U.val.val (D.move (· + a)) v T := rfl

theorem shift_continuous (a : ℂ) : Continuous (shift F hw hd τ a) :=
  ((point_continuous F hw hd τ a).comp continuous_subtype_val).subtype_mk _

theorem shift_zero (U : Evaluation F τ) : shift F hw hd τ 0 U = U := by
  apply Subtype.ext
  apply Subtype.ext
  funext D v T
  exact congrArg (fun p : D.leg → ℂ => U.val.val (Config.of p) v T) (funext fun i => add_zero (D.point i))

theorem shift_add (a b : ℂ) (U : Evaluation F τ) :
    shift F hw hd τ a (shift F hw hd τ b U) = shift F hw hd τ (a+b) U := by
  apply Subtype.ext
  apply Subtype.ext
  funext D v T
  exact congrArg (fun p : D.leg → ℂ => U.val.val (Config.of p) v T) (funext fun i => add_assoc (D.point i) a b)

theorem shift_comm (a b : ℂ) : Function.Commute (shift F hw hd τ a) (shift F hw hd τ b) := by
  intro U
  rw [shift_add,shift_add,add_comm]

end
end ZilberPink.Spectrum.Adelic
