import Mathlib.MeasureTheory.Integral.Average
import ZilberPink.Spectrum.Adelic.Charts

/-!
# Passing finite tests to a common limit

For §A9 of OpenAI, *Adelic comparison for tensors and Hodge
filtrations*, take the intersection of the closed sets of
approximable data. First pass each integer combination of tests
to this intersection, then choose a single probability law there.
This argument needs no metrizability.
-/

namespace ZilberPink.Spectrum.Adelic
open Set MeasureTheory
noncomputable section
variable {V A J : Type*} [TopologicalSpace V] [CompactSpace V]

/-- One realization of an integer combination suffices. It may be
chosen where any prescribed almost sure property holds. -/
theorem exists_test [MeasurableSpace V] [BorelSpace V] (μ : ProbabilityMeasure V)
    {good : V → Prop} (hg : ∀ᵐ x ∂(μ : Measure V), good x)
    (p : J → V → ℝ) (s : Finset J) (n : J → ℕ)
    (hc : ∀ j ∈ s, Continuous (p j))
    (hp : ∀ j ∈ s, 0 ≤ ∫ x, p j x ∂(μ : Measure V)) :
    ∃ x, good x ∧ 0 ≤ ∑ j ∈ s, (n j : ℝ) * p j x := by
  let f j x := (n j : ℝ) * p j x
  have hi (j) (hj : j ∈ s) : Integrable (f j) (μ : Measure V) :=
    (continuous_const.mul (hc j hj)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  obtain ⟨x,hx,h⟩ := exists_notMem_null_integral_le (integrable_finsetSum s hi) (ae_iff.mp hg)
  refine ⟨x,not_not.mp hx,le_trans ?_ h⟩
  rw [integral_finsetSum s hi]
  exact Finset.sum_nonneg fun j hj => by
    rw [show f j = fun x => (n j : ℝ) * p j x from rfl, integral_const_mul]
    exact mul_nonneg (Nat.cast_nonneg _) (hp j hj)

def limitSet (R : Finset A → Set V) := ⋂ t, closure (R t)

/-- Each finite test can use a different realization. The law
on the limiting space meets all constraints in expectation. -/
theorem select_limit [T2Space V] (R : Finset A → Set V) (hR : Antitone R)
    (p : J → V → ℝ) (hc : ∀ j, Continuous (p j))
    (hp : ∀ (t : Finset A) (s : Finset J) (n : J → ℕ),
      ∃ x ∈ R t, 0 ≤ ∑ j ∈ s, (n j : ℝ) * p j x)
    [MeasurableSpace (limitSet R)] [BorelSpace (limitSet R)] :
    ∃ μ : ProbabilityMeasure (limitSet R), ∀ j, 0 ≤ ∫ x, p j x.val ∂(μ : Measure (limitSet R)) := by
  classical
  have hk : IsClosed (limitSet R) := isClosed_iInter fun _ => isClosed_closure
  haveI := isCompact_iff_compactSpace.mp hk.isCompact
  apply Local.select_probability (fun j (x : limitSet R) => p j x.val)
    (fun j => (hc j).comp continuous_subtype_val)
  intro s n
  let T := {x | 0 ≤ ∑ j ∈ s, (n j : ℝ) * p j x}
  have ht : IsClosed T := isClosed_le continuous_const
    (continuous_finsetSum s fun j _ => continuous_const.mul (hc j))
  obtain ⟨x,hx,hy⟩ := ht.isCompact.inter_iInter_nonempty (fun t => closure (R t))
    (fun _ => isClosed_closure) (by
      intro u
      obtain ⟨x,hx,hy⟩ := hp (u.biUnion id) s n
      exact ⟨x,hy,mem_iInter₂.mpr fun t ht =>
        subset_closure (hR (Finset.subset_biUnion_of_mem id ht) hx)⟩)
  exact ⟨⟨x,hy⟩,hx⟩

end
end ZilberPink.Spectrum.Adelic

/-!
## Product bounds as continuous moment inequalities

The places outside the finite test set must have norm at most
one. All tests on nonzero arrays are continuous because the
coordinate extraction bound is strictly positive.
-/

namespace ZilberPink.Spectrum.Adelic
noncomputable section
open Tensor Local Parity
variable {K : Type*} [Field K] [NumberField K] [Scaling K]
    {W : Config ℂ → ℝ} (F : ModularFamily K W)
open MeasureTheory
variable (τ : ℝ)

structure Constraint (K : Type*) [Field K] [NumberField K] [Scaling K] where
  config : Config ℂ
  array : Regular config.leg K
  places : Finset (Places K)
  outside : ∀ v ∉ places, (Scaled.placesNorm v).norm array.val ≤ 1

def moment (i : Constraint K) (U : Point F τ) :=
  ∑ v ∈ i.places, Scaled.weight v *
    (Real.log (U.val i.config v i.array.val) - F.prices i.config (ofRaw i.array.val))

theorem Point.positive (U : Point F τ) (D : Config ℂ) (v : Places K) (X : Regular D.leg K) :
    0 < U.val D v X.val := by
  obtain ⟨j,hj⟩ := X.property
  exact (Real.rpow_pos_of_pos ((Scaled.placesNorm (ι:=D.leg) v).a.pos hj) τ).trans_le
    ((U.property D v X.val).2.2 j)

theorem continuous_moment (i : Constraint K) : Continuous (moment F τ i) := by
  refine continuous_finsetSum _ fun v _ => continuous_const.mul (Continuous.sub ?_ continuous_const)
  exact ((continuous_coordinate i.config v i.array.val).comp continuous_subtype_val).log
    (fun U => (Point.positive F τ U i.config v i.array).ne')

variable (hw : ∀ C, 0 ≤ W C) (hd : ∀ a b, W (Config.pair a b) = dist a b)
  (hm : F.IsMinimal) (ht : 0 < τ)

/-- A chart containing the requested positions and two auxiliary
points. These guarantee positive width even for collapsed inputs. -/
def chartFor (s : Finset ℂ) : Chart F := by
  classical
  let p := insert (0:ℂ) (insert 1 s)
  let a : ↥p := ⟨0,by simp [p]⟩
  let b : ↥p := ⟨1,by simp [p]⟩
  letI : Nontrivial ↥p := ⟨⟨a,b,fun e => zero_ne_one (congrArg Subtype.val e)⟩⟩
  let C := Config.of (Subtype.val : ↥p → ℂ)
  have h := F.pair_le C (hw C) a b
  rw [hd] at h
  have hp : 0 < W C := (dist_pos.mpr (zero_ne_one : (0:ℂ) ≠ 1)).trans_le h
  exact ⟨C,Subtype.val_injective,W C,hp,F.eval C,
    fun _ _ he => F.mono C _ _ (OrderKind.modular.of_le he),fun _ => rfl⟩

omit [Scaling K] in
theorem covers_chartFor (s : Finset ℂ) : Covers F (chartFor F hw hd s) s := by
  intro x hx
  exact ⟨(⟨x,by simp [hx]⟩ : ↥(insert (0:ℂ) (insert 1 s))),rfl⟩

include hm ht in
theorem chart_law [NumberField.IsTotallyComplex K] (s : Finset ℂ) :
    let c := chartFor F hw hd s
    letI := borel (c.sample τ)
    ∃ μ : ProbabilityMeasure (c.sample τ), LabelLaw c.eval (c.q τ) μ ∧
      ∀ᵐ ψ ∂(μ : Measure (c.sample τ)), SharpLabels c.eval (c.q τ) ψ := by
  let c := chartFor F hw hd s
  exact minimal_prices F hw hd hm c.frame.point c.pos (c.q_pos τ ht) (c.q_lt τ ht)

end
end ZilberPink.Spectrum.Adelic

/-!
## One product law for the whole plane

Each finite group of expectation tests fits in one chart.
Convert the normalized inequalities to common logarithmic units
before using compactness. Auxiliary points allow tests on
configurations of width zero.
-/

namespace ZilberPink.Spectrum.Adelic
noncomputable section
open Tensor Local Parity
variable {K : Type*} [Field K] [NumberField K] [Scaling K]
    {W : Config ℂ → ℝ} (F : ModularFamily K W)
open MeasureTheory
variable (τ : ℝ) (hw : ∀ C, 0 ≤ W C) (hd : ∀ a b, W (Config.pair a b) = dist a b)
  (hm : F.IsMinimal) (ht : 0 < τ)

def point (c : Chart F) (ψ : c.sample τ) : Point F τ := ⟨c.expand τ ψ,c.expand_range τ ht ψ hw⟩

theorem point_continuous (c : Chart F) : Continuous (point F τ hw ht c) :=
  (c.continuous_expand τ ht).subtype_mk _

private def placed (i : Constraint K) (c : Chart F) (f : i.config.leg → c.frame.leg) :
    Regular c.frame.leg K := ⟨Raw.merge f i.array.val,by
      obtain ⟨x,hx⟩ := i.array.property
      exact ⟨fun _ j => x j,hx⟩⟩

theorem point_moment (i : Constraint K) (c : Chart F) (f : i.config.leg → c.frame.leg)
    (he : i.config.point = c.frame.point ∘ f) (ψ : c.sample τ) :
    moment F τ i (point F τ hw ht c ψ) = (c.w+τ) * ∑ v ∈ i.places, Scaled.weight v *
      (Real.log ((ψ v).value (placed F i c f)) - geometric c.eval (c.q τ) (placed F i c f)) := by
  let X := placed F i c f
  have h : F.prices i.config (ofRaw i.array.val) = c.w * Real.log (c.eval (ofRaw X.val)) :=
    (F.compatible i.config c.frame f he _).trans (c.price _)
  rw [moment,Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hp := (ψ v).positive (valid_weighted c.eval c.mono _ (c.q_pos τ ht) (c.q_lt τ ht).le) X
  change _ * (Real.log (c.expand τ ψ _ v _) - _) = (c.w+τ) * (_ * (_ - _))
  rw [c.expand_at τ ψ v f he,h]
  change _ * (Real.log ((ψ v).eval X.val ^ (c.w+τ)) - _) =
    (c.w+τ) * (_ * (Real.log ((ψ v).value X) - (1-c.q τ)*Real.log (c.eval (ofRaw X.val))))
  rw [(ψ v).applies X,Real.log_rpow hp, mul_left_comm (c.w+τ),mul_sub (c.w+τ),← mul_assoc (c.w+τ),
    mul_comm (c.w+τ) (1-c.q τ), c.width_mul τ ht]

open Classical in
theorem chart_moment (i : Constraint K) (c : Chart F)
    [MeasurableSpace (c.sample τ)] [BorelSpace (c.sample τ)]
    {μ : ProbabilityMeasure (c.sample τ)} (hμ : LabelLaw c.eval (c.q τ) μ)
    (f : i.config.leg → c.frame.leg) (he : i.config.point = c.frame.point ∘ f) :
    0 ≤ ∫ ψ, moment F τ i (point F τ hw ht c ψ) ∂(μ : Measure (c.sample τ)) := by
  let X := placed F i c f
  have ho : ∀ v ∉ i.places, (Scaled.placesNorm v).norm X.val ≤ 1 :=
    fun v hv => (c.norm_merge v f i.array.val).le.trans (i.outside v hv)
  have ha := hμ X 0 (.base _) i.places ho
  simp only [Nat.cast_zero,zero_mul,zero_div,mul_zero] at ha
  simp_rw [point_moment F τ hw ht i c f he]
  rw [integral_const_mul]
  exact mul_nonneg (add_pos c.pos ht).le ha

include hw hd hm ht
variable [NumberField.IsTotallyComplex K]

theorem local_test (t : Finset ℂ) (s : Finset (Constraint K)) (n : Constraint K → ℕ) :
    ∃ u ∈ localPoints F τ t, 0 ≤ ∑ i ∈ s, (n i:ℝ) * moment F τ i u := by
  classical
  let r := t ∪ s.biUnion (fun i => sites i.config)
  let c := chartFor F hw hd r
  have hc := covers_chartFor F hw hd r
  haveI (v : Places K) : CompactSpace (Character (costsAt c.eval Scaled.placesNorm (c.q τ) v)) :=
    Character.compact (valid_weighted c.eval c.mono _ (c.q_pos τ ht) (c.q_lt τ ht).le)
  borelize (c.sample τ)
  obtain ⟨μ,hμ,hg⟩ := chart_law F τ hw hd hm ht r
  let p (i : Constraint K) (ψ : c.sample τ) := moment F τ i (point F τ hw ht c ψ)
  have hp i (hi : i ∈ s) : 0 ≤ ∫ ψ, p i ψ ∂(μ : Measure (c.sample τ)) := by
    have hr : Inside i.config r := fun j => Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨i,hi,inside_sites _ j⟩)
    obtain ⟨f,hf⟩ := Covers.factors F hc hr
    exact chart_moment F τ hw ht i c hμ f hf
  obtain ⟨ψ,hψ,h⟩ := exists_test μ hg p s n
    (fun i _ => (continuous_moment F τ i).comp (point_continuous F τ hw ht c)) hp
  refine ⟨point F τ hw ht c ψ, ⟨c,ψ,fun x hx => hc x (Finset.mem_union_left _ hx),hψ,?_⟩,h⟩
  exact fun D f hf v T => c.expand_at τ ψ v f hf T

theorem plane_law :
    letI := borel (Evaluation F τ)
    ∃ μ : ProbabilityMeasure (Evaluation F τ),
      ∀ i, 0 ≤ ∫ u, moment F τ i u.val ∂(μ : Measure (Evaluation F τ)) := by
  borelize ↥(limitSet (localPoints F τ))
  exact select_limit (localPoints F τ) (antitone_local F τ) (moment F τ)
    (continuous_moment F τ) (local_test F τ hw hd hm ht)

end
end ZilberPink.Spectrum.Adelic
