import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Analysis.Convex.Cone.Dual
import Mathlib.Analysis.SpecificLimits.Basic
import ZilberPink.Spectrum.Local.Envelope

/-!
# Simultaneous nonnegative expectations

For a finite list, the vectors of expectations form a compact
convex set. A separating linear form would violate the hypothesis
on nonnegative combinations. Compactness of the probability
measures then gives one measure for the entire family.

See OpenAI, *Adelic comparison for tensors and Hodge filtrations*,
§A8, and *Arithmetic tensor geometry*, Corollary 8.4.
-/

namespace ZilberPink.Spectrum.Local
open MeasureTheory Set Filter
noncomputable section
variable {X I : Type*} [TopologicalSpace X] [CompactSpace X]

private theorem real_weights [Fintype I] (p : I → X → ℝ) (hc : ∀ i, Continuous (p i))
    (hp : ∀ n : I → ℕ, ∃ x, 0 ≤ ∑ i, (n i : ℝ) * p i x)
    (a : I → ℝ) (ha : ∀ i, 0 ≤ a i) : ∃ x, 0 ≤ ∑ i, a i * p i x := by
  let A := {v : (I → ℝ) × X | 0 ≤ ∑ i, v.1 i * p i v.2}
  have hA : IsClosed A := isClosed_le continuous_const (continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp continuous_fst).mul ((hc i).comp continuous_snd))
  let b (t : ℝ) (i : I) := (⌊a i * t⌋₊ : ℝ) / t
  have ht : Tendsto b atTop (nhds a) :=
    tendsto_pi_nhds.mpr fun i => tendsto_nat_floor_mul_div_atTop (ha i)
  have hb : ∀ᶠ t in atTop, b t ∈ Prod.fst '' A := by
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    obtain ⟨x, hx⟩ := hp fun i => ⌊a i * t⌋₊
    refine ⟨(b t,x), ?_, rfl⟩
    simpa only [A,mem_setOf_eq,b,div_mul_eq_mul_div,←Finset.sum_div] using div_nonneg hx ht
  obtain ⟨⟨_, x⟩, hx, rfl⟩ := (isClosedMap_fst_of_compactSpace A hA).mem_of_tendsto ht hb
  exact ⟨x, hx⟩

variable [T2Space X] [MeasurableSpace X] [BorelSpace X] (p : I → X → ℝ) (hc : ∀ i, Continuous (p i))

private def moments (μ : ProbabilityMeasure X) (i : I) := ∫ x, p i x ∂(μ : Measure X)

include hc

omit [T2Space X] in
private theorem continuous_moment (i : I) : Continuous (fun μ : ProbabilityMeasure X => moments p μ i) :=
  ProbabilityMeasure.continuous_integral_continuousMap (⟨p i, hc i⟩ : C(X, ℝ))

omit [T2Space X] in
private theorem convex_moments : Convex ℝ (range (moments p)) := by
  rintro _ ⟨μ,rfl⟩ _ ⟨ν,rfl⟩ a b ha hb he
  let M := ENNReal.ofReal a • (μ : Measure X) + ENNReal.ofReal b • (ν : Measure X)
  have hm : IsProbabilityMeasure M := ⟨by
    simp [M,←ENNReal.ofReal_add ha hb,he]⟩
  refine ⟨⟨M,hm⟩,funext fun i => ?_⟩
  have hi (ρ : ProbabilityMeasure X) : Integrable (p i) (ρ : Measure X) :=
    (hc i).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change (∫ x, p i x ∂M) = _
  unfold M
  rw [integral_add_measure ((hi μ).smul_measure ENNReal.ofReal_ne_top)
    ((hi ν).smul_measure ENNReal.ofReal_ne_top),integral_smul_measure,integral_smul_measure,
    ENNReal.toReal_ofReal ha,ENNReal.toReal_ofReal hb]
  rfl

private theorem finite_selection [Fintype I]
    (hp : ∀ n : I → ℕ, ∃ x, 0 ≤ ∑ i, (n i : ℝ) * p i x) :
    ∃ μ : ProbabilityMeasure X, ∀ i, 0 ≤ moments p μ i := by
  classical
  by_contra hn
  let C := ProperCone.positive ℝ (I → ℝ)
  have hd : Disjoint (range (moments p)) (C : Set (I → ℝ)) := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨μ, rfl⟩ hm
    exact hn ⟨μ, hm⟩
  have hk := isCompact_range (continuous_pi (continuous_moment p hc))
  obtain ⟨f, hf, hg⟩ := C.hyperplane_separation (convex_moments p hc) hk hd
  let e (i j : I) := if i = j then (1:ℝ) else 0
  have he (i : I) : 0 ≤ f (e i) := hf _ (show ∀ j, 0 ≤ e i j from fun j => by unfold e; positivity)
  have hsum (v : I → ℝ) : f v = ∑ i, f (e i) * v i := by
    have hv : v = ∑ i, v i • e i := by ext j; simp [e, Finset.sum_apply, mul_ite]
    conv_lhs => rw [hv, map_sum]
    simp only [map_smul, smul_eq_mul, mul_comm]
  obtain ⟨x, hx⟩ := real_weights p hc hp (fun i => f (e i)) he
  let μ : ProbabilityMeasure X := ⟨Measure.dirac x, inferInstance⟩
  have hm := hg _ (mem_range_self μ)
  rw [hsum] at hm
  simp only [moments, μ, ProbabilityMeasure.coe_mk, integral_dirac] at hm
  exact hm.not_ge hx

/-- Nonnegative integer combinations suffice to test simultaneous
nonnegativity in expectation, even for infinitely many constraints. -/
theorem select_probability
    (hp : ∀ s : Finset I, ∀ n : I → ℕ, ∃ x, 0 ≤ ∑ i ∈ s, (n i : ℝ) * p i x) :
    ∃ μ : ProbabilityMeasure X, ∀ i, 0 ≤ ∫ x, p i x ∂(μ : Measure X) := by
  classical
  let A (i : I) := {μ : ProbabilityMeasure X | 0 ≤ moments p μ i}
  have ha (i : I) : IsClosed (A i) := isClosed_le continuous_const (continuous_moment p hc i)
  obtain ⟨μ, _, hμ⟩ := isCompact_univ.inter_iInter_nonempty A ha (by
    intro s
    obtain ⟨ν, hν⟩ := finite_selection (fun i : s => p i) (fun i => hc i) (by
      intro n
      let m (i : I) := if h : i ∈ s then n ⟨i, h⟩ else 0
      obtain ⟨x, hx⟩ := hp s m
      rw [← Finset.sum_attach] at hx
      exact ⟨x, by simpa [m] using hx⟩)
    exact ⟨ν, mem_univ _, mem_iInter₂.mpr fun i hi => hν ⟨i, hi⟩⟩)
  exact ⟨μ, mem_iInter.mp hμ⟩

end
end ZilberPink.Spectrum.Local

/-!
## Choosing functionals at all places simultaneously

A test specifies a finite set of places and a lower bound for
the sum of local excesses. Omitted places must have nonpositive
excess. Taking a product of arrays on the union of two place
sets then strengthens the sum of the two tests.
-/

namespace ZilberPink.Spectrum.Local
open Set
noncomputable section
variable {V : Type*} {ι : Type} {K : Type*} [Field K]

abbrev Samples (R : V → Raw ι K → ℝ) := ∀ v, Character (R v)

structure Test (V : Type*) (ι : Type) (K : Type*) [Field K] where
  places : Finset V
  array : Regular ι K
  bonus : ℝ

namespace Test
variable (i j : Test V ι K)

open Classical in
def join : Test V ι K :=
  ⟨i.places ∪ j.places, i.array.times j.array, i.bonus+j.bonus⟩

variable (R : V → Raw ι K → ℝ) (w : V → ℝ) (G : Regular ι K → ℝ)

def margin (f : Samples R) :=
  (∑ v ∈ i.places, w v * (Real.log ((f v).value i.array) - G i.array)) - i.bonus

def threshold :=
  (∑ v ∈ i.places, w v * (Real.log (rate (R v) i.array) - G i.array)) - i.bonus

def omitted : Prop := ∀ v ∉ i.places, Real.log (rate (R v) i.array) ≤ G i.array

variable {R} (hR : ∀ v, ValidCost (R v))
include hR

theorem continuous : Continuous (i.margin R w G) := by
  apply Continuous.sub _ continuous_const
  refine continuous_finsetSum _ fun v _ => continuous_const.mul (Continuous.sub ?_ continuous_const)
  exact ((Character.continuous_value i.array).comp (continuous_apply v)).log
    (fun f => ((f v).positive (hR v) i.array).ne')

theorem attainable : ∃ f, i.margin R w G f = i.threshold R w G := by
  choose f hf using fun v => (envelope (hR v) i.array).1
  exact ⟨f, by simp only [margin, threshold, hf]⟩

variable {w G} (hw : ∀ v, 0 ≤ w v) (hg : ∀ a b : Regular ι K, G (a.times b) = G a + G b)
include hw hg

theorem margin_join_le (hi : i.omitted R G) (hj : j.omitted R G) (f : Samples R) :
    (i.join j).margin R w G f ≤ i.margin R w G f + j.margin R w G f := by
  classical
  let L (k : Test V ι K) (v) := w v * (Real.log ((f v).value k.array) - G k.array)
  have plus (v) : L (i.join j) v = L i v + L j v := by
    simp only [L, join, Character.mult, hg,
      Real.log_mul ((f v).positive (hR v) i.array).ne' ((f v).positive (hR v) j.array).ne']
    ring
  let s := i.places ∪ j.places
  have bound (k : Test V ι K) (hk : k.places ⊆ s) (ho : k.omitted R G) :
      ∑ v ∈ s, L k v ≤ ∑ v ∈ k.places, L k v := by
    have hm (v) (hv : v ∈ s \ k.places) : L k v ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (hw v) (sub_nonpos.mpr
        ((Real.log_le_log ((f v).positive (hR v) _) ((f v).le_rate (hR v) _)).trans
          (ho _ (Finset.mem_sdiff.mp hv).2)))
    rw [← Finset.sum_sdiff hk]
    exact add_le_of_nonpos_left (Finset.sum_nonpos hm)
  change (∑ v ∈ s, L (i.join j) v) - (i.bonus+j.bonus) ≤
    (∑ v ∈ i.places, L i v) - i.bonus + ((∑ v ∈ j.places, L j v) - j.bonus)
  simp only [plus, Finset.sum_add_distrib]
  linarith only [bound i Finset.subset_union_left hi, bound j Finset.subset_union_right hj]

end Test

private theorem integer_tests {A I : Type*} [Nonempty A] (p : I → A → ℝ)
    (hp : ∀ i, ∃ a, 0 ≤ p i a) (hj : ∀ i j, ∃ k, ∀ a, p k a ≤ p i a + p j a)
    (s : Finset I) (n : I → ℕ) : ∃ a, 0 ≤ ∑ i ∈ s, (n i : ℝ) * p i a := by
  classical
  let T (u : A → ℝ) := (∀ a, 0 ≤ u a) ∨ ∃ i, ∀ a, p i a ≤ u a
  have ha {u v} (hu : T u) (hv : T v) : T (fun a => u a + v a) := by
    rcases hu with hu | ⟨i, hi⟩ <;> rcases hv with hv | ⟨j, hv⟩
    · exact .inl (fun a => add_nonneg (hu a) (hv a))
    · exact .inr ⟨j, fun a => (hv a).trans (le_add_of_nonneg_left (hu a))⟩
    · exact .inr ⟨i, fun a => (hi a).trans (le_add_of_nonneg_right (hv a))⟩
    obtain ⟨k, hk⟩ := hj i j
    exact .inr ⟨k, fun a => (hk a).trans (add_le_add (hi a) (hv a))⟩
  have hw (i) (m : ℕ) : T (fun a => (m:ℝ) * p i a) := by
    induction m with
    | zero => exact .inl (by simp)
    | succ m ih =>
      simp only [Nat.cast_succ, add_mul, one_mul]
      exact ha ih (.inr ⟨i, fun _ => le_rfl⟩)
  have h : T (fun a => ∑ i ∈ s, (n i : ℝ) * p i a) := by
    induction s using Finset.induction_on with
    | empty => exact .inl (by simp)
    | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact ha (hw _ _) ih
  rcases h with h | ⟨i, hi⟩
  · exact ⟨Classical.arbitrary A, h _⟩
  obtain ⟨a, ha⟩ := hp i
  exact ⟨a, ha.trans (hi a)⟩

open MeasureTheory

variable {R : V → Raw ι K → ℝ} {w : V → ℝ} {G : Regular ι K → ℝ}

theorem simultaneous [MeasurableSpace (Samples R)] [BorelSpace (Samples R)]
    (hR : ∀ v, ValidCost (R v)) (hw : ∀ v, 0 ≤ w v)
    (hg : ∀ a b : Regular ι K, G (a.times b) = G a + G b) (P : Set (Test V ι K))
    (hj : ∀ i ∈ P, ∀ j ∈ P, i.join j ∈ P)
    (ho : ∀ i ∈ P, i.omitted R G) (hm : ∀ i ∈ P, 0 ≤ i.threshold R w G) :
    ∃ μ : ProbabilityMeasure (Samples R),
      ∀ i ∈ P, 0 ≤ ∫ f, i.margin R w G f ∂(μ : Measure (Samples R)) := by
  haveI (v : V) : CompactSpace (Character (R v)) := Character.compact (hR v)
  haveI (v : V) : Nonempty (Character (R v)) :=
    ⟨(envelope (hR v) .one).1.choose⟩
  let p (i : P) := i.val.margin R w G
  have hp (i : P) : ∃ f, 0 ≤ p i f := by
    obtain ⟨f, hf⟩ := i.val.attainable w G hR
    exact ⟨f, (hm _ i.2).trans_eq hf.symm⟩
  have ha (i j : P) : ∃ k : P, ∀ f, p k f ≤ p i f + p j f :=
    ⟨⟨_, hj _ i.2 _ j.2⟩, i.val.margin_join_le j.val hR hw hg (ho _ i.2) (ho _ j.2)⟩
  obtain ⟨μ, hμ⟩ := select_probability p (fun i => i.val.continuous w G hR) (integer_tests p hp ha)
  exact ⟨μ, fun i hi => hμ ⟨i, hi⟩⟩

end
end ZilberPink.Spectrum.Local
