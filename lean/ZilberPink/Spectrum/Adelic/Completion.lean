import ZilberPink.Spectrum.Adelic.Addition
import ZilberPink.Spectrum.Local.Completion
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Prices of complex tensors

At an infinite place of a totally complex field the coefficient
image is dense. Extend the normalized price by continuity and
restore its original units. This is the fixed-format extension
in §A9 of OpenAI, *Adelic comparison for tensors and Hodge
filtrations*.
-/

namespace ZilberPink.Spectrum.Adelic.Evaluation
open NumberField Local
noncomputable section
variable {K : Type*} [Field K] [NumberField K] [Scaling K] [IsTotallyComplex K]
  {W : Config ℂ → ℝ} {F : ModularFamily K W} {τ : ℝ}
  (z : Evaluation F τ) (ht : 0 < τ) (hw : ∀ D, 0 ≤ W D) (C : Config ℂ) (v : InfinitePlace K)

include ht hw in
private theorem positive_width : 0 < sumWidth W τ C :=
  (add_pos_of_nonneg_of_pos (hw C) ht).trans_le (sumWidth_ge C ht.le)

private def completed := (z.archPrice ht hw C v).completion
  (div_pos ht (positive_width ht hw C)) (dense_embedding v.embedding)

def complexPrice (A : Raw C.leg ℂ) : ℝ := (z.completed ht hw C v).val A ^ sumWidth W τ C

theorem complex_map (A : Raw C.leg K) :
    z.complexPrice ht hw C v (A.mapField v.embedding) = z.price C (.inl v) A := by
  unfold complexPrice completed
  rw [Price.completion_val]
  exact Real.rpow_inv_rpow (z.nonneg C (.inl v) A) (positive_width ht hw C).ne'

theorem complex_continuous (A : Raw C.leg ℂ) :
    Continuous (fun u : A.Index → ℂ => z.complexPrice ht hw C v (A.replace u)) := by
  have he := positive_width ht hw C
  exact ((z.completed ht hw C v).continuous_val (div_pos ht he) A).rpow_const fun _ => .inr he.le

theorem continuous_complexPrice (A : Raw C.leg ℂ) :
    Continuous (fun z : Evaluation F τ => z.complexPrice ht hw C v A) := by
  have he := positive_width ht hw C
  have hc (T : Raw C.leg K) : Continuous (fun z : Evaluation F τ => (z.archPrice ht hw C v).val T) := by
    have h : Continuous (fun z : Evaluation F τ => z.price C (.inl v) T) :=
      (continuous_coordinate C (.inl v) T).comp (continuous_subtype_val.comp continuous_subtype_val)
    exact h.rpow_const fun _ => .inr (inv_nonneg.mpr he.le)
  have h := Price.continuous_completion (fun z : Evaluation F τ => z.archPrice ht hw C v) hc
    (div_pos ht he) (dense_embedding v.embedding) A
  exact h.rpow_const fun _ => .inr he.le

theorem complex_nonneg (A : Raw C.leg ℂ) : 0 ≤ z.complexPrice ht hw C v A :=
  Real.rpow_nonneg ((z.completed ht hw C v).nonneg A) _

theorem complex_lower (A : Raw C.leg ℂ) (i : A.Index) :
    ‖A.val i‖ ^ τ ≤ z.complexPrice ht hw C v A := by
  have he := positive_width ht hw C
  have hl := (z.completed ht hw C v).lower A i
  change ‖A.val i‖ ^ (τ / sumWidth W τ C) ≤ _ at hl
  have h := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hl he.le
  rwa [← Real.rpow_mul (norm_nonneg _),div_mul_cancel₀ _ he.ne'] at h

theorem complex_pos {A : Raw C.leg ℂ} (hA : A.val ≠ 0) : 0 < z.complexPrice ht hw C v A := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hA
  exact (Real.rpow_pos_of_pos (norm_pos_iff.mpr hi) τ).trans_le (z.complex_lower ht hw C v A i)

theorem complex_one : z.complexPrice ht hw C v .one = 1 := by
  rw [complexPrice,Price.one,Real.one_rpow]

theorem complex_relabel {A B : Raw C.leg ℂ} (h : A.Relabel B) :
    z.complexPrice ht hw C v A = z.complexPrice ht hw C v B :=
  congrArg (· ^ sumWidth W τ C) ((z.completed ht hw C v).relabel h)

theorem complex_times (A B : Raw C.leg ℂ) :
    z.complexPrice ht hw C v (A.times B) = z.complexPrice ht hw C v A * z.complexPrice ht hw C v B := by
  let P := z.completed ht hw C v
  unfold complexPrice
  rw [Price.times,Real.mul_rpow (P.nonneg A) (P.nonneg B)]

theorem complex_scale (A : Raw C.leg ℂ) (b : ℂ) :
    z.complexPrice ht hw C v (A.replace (fun i => b * A.val i)) = ‖b‖ ^ τ * z.complexPrice ht hw C v A := by
  let P := z.completed ht hw C v
  unfold complexPrice Raw.replace
  rw [Price.scale]
  change (‖b‖ ^ (τ / sumWidth W τ C) * P.val A) ^ sumWidth W τ C = _
  rw [Real.mul_rpow (Real.rpow_nonneg (norm_nonneg b) _) (P.nonneg A),← Real.rpow_mul (norm_nonneg b),
    div_mul_cancel₀ _ (positive_width ht hw C).ne']

theorem complex_zero (A : Raw C.leg ℂ) : z.complexPrice ht hw C v A = 0 ↔ A.val = 0 := by
  refine ⟨fun h => not_not.mp fun hn => (z.complex_pos ht hw C v hn).ne' h,fun h => ?_⟩
  have hs := z.complex_scale ht hw C v A 0
  have he : (fun i => 0 * A.val i) = A.val := funext fun i => (zero_mul _).trans (congrFun h i).symm
  rwa [he,norm_zero,Real.zero_rpow ht.ne',zero_mul] at hs

end
end ZilberPink.Spectrum.Adelic.Evaluation

/-!
## Extending prices to a finite-place completion

Use the norm of Mathlib's adic completion. A rescaling of the
absolute value divides the coefficient exponent by the same factor.
In §A9 of OpenAI, *Adelic comparison for tensors and Hodge
filtrations*, the coefficient estimate is uniform over the sample
space. Extend into its space of continuous real functions.
-/

namespace ZilberPink.Spectrum.Adelic
open NumberField
noncomputable section
variable {K : Type*} [Field K] [NumberField K] (v : FinitePlace K)

abbrev Kv := v.maximalIdeal.adicCompletion K

abbrev embed : K →+* Kv v := FinitePlace.embedding v.maximalIdeal

theorem dense_finite : DenseRange (embed v) := by
  let e := WithVal.equiv (v.maximalIdeal.valuation K)
  refine (UniformSpace.Completion.denseRange_coe (α:=WithVal (v.maximalIdeal.valuation K))).mono ?_
  rintro _ ⟨x,rfl⟩
  exact ⟨e x,rfl⟩

theorem finite_entries (I : Type*) : DenseRange (fun u : I → K => embed v ∘ u) :=
  DenseRange.piMap fun _ => dense_finite v

private theorem extend_holder {I V Y : Type*} [PseudoMetricSpace V] [MetricSpace Y] [CompleteSpace Y]
    (e : I → V) (he : DenseRange e) (f : I → Y) {c q : ℝ} (hq : 0 < q)
    (h : ∀ x y, dist (f x) (f y) ≤ c * dist (e x) (e y)^q) :
    ∃ g : V → Y, Continuous g ∧ ∀ x, g (e x) = f x := by
  letI := PseudoMetricSpace.induced e inferInstance
  have hi : IsUniformInducing e := ((isometry_iff_dist_eq (f:=e)).mpr (fun _ _ => rfl)).isUniformInducing
  have hf : UniformContinuous f := by
    refine Metric.uniformContinuous_iff.mpr fun ε hε => ?_
    have hc : Continuous (fun t : ℝ => c*t^q) := continuous_const.mul (Real.continuous_rpow_const hq.le)
    obtain ⟨δ,hδ,ht⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x:=0)) ε hε
    refine ⟨δ,hδ,fun x y hxy => (h x y).trans_lt ?_⟩
    have hu := ht (x:=dist x y) (by simpa using hxy)
    rw [Real.zero_rpow hq.ne',mul_zero,Real.dist_eq,sub_zero] at hu
    exact (abs_lt.mp hu).2
  exact ⟨_,(uniformContinuous_uniformly_extend hi he hf).continuous, uniformly_extend_of_ind hi he hf⟩

namespace Evaluation
variable [Scaling K] {W : Config ℂ → ℝ} {F : ModularFamily K W} {τ : ℝ}
  (z : Evaluation F τ) (ht : 0 < τ) (hw : ∀ C, 0 ≤ W C) (C : Config ℂ) (v : FinitePlace K)

include ht hw in
private theorem triangle (A : Raw C.leg K) (x y : A.Index → K) :
    let P := z.price C (.inr v)
    let u := (W C+τ)⁻¹
    P (A.replace (x+y))^u ≤ P (A.replace x)^u + P (A.replace y)^u := by
  let P := z.price C (.inr v)
  let u := (W C+τ)⁻¹
  have hn (T) : 0 ≤ P T := z.nonneg C (.inr v) T
  have hu : 0 < u := inv_pos.mpr (add_pos_of_nonneg_of_pos (hw C) ht)
  have h := z.finite_sum ht hw C v A x y
  dsimp only at h
  by_cases hz : W C = 0
  · rw [if_pos hz] at h
    refine (Real.rpow_le_rpow (hn _) h hu.le).trans ?_
    rw [Real.rpow_max (hn _) (hn _) hu.le]
    exact max_le (le_add_of_nonneg_right (Real.rpow_nonneg (hn _) _))
      (le_add_of_nonneg_left (Real.rpow_nonneg (hn _) _))
  rw [if_neg hz] at h
  let r := W C*u
  have hr : 0 ≤ r := mul_nonneg (hw C) hu.le
  have hr' : r ≤ 1 := (div_le_one (add_pos_of_nonneg_of_pos (hw C) ht)).mpr (le_add_of_nonneg_right ht.le)
  have he (T) : (P T ^ (W C)⁻¹)^r = P T ^ u := by
    rw [← Real.rpow_mul (hn T),show (W C)⁻¹*r = u from inv_mul_cancel_left₀ hz u]
  have hh := (Real.rpow_le_rpow (Real.rpow_nonneg (hn _) _) h hr).trans
    (Real.rpow_add_le_add_rpow (Real.rpow_nonneg (hn _) _) (Real.rpow_nonneg (hn _) _) hr hr')
  rwa [he,he,he] at hh

private def finiteSoft := z.softened ht C (.inr v) (hw C) (W C + τ) le_rfl (triangle z ht hw C v)

private theorem holder (A : Raw C.leg K) (x y : A.Index → K) :
    let q := τ/(W C+τ)
    let P := z.finiteSoft ht hw C v
    dist (P.val (A.replace x)) (P.val (A.replace y)) ≤
      (Fintype.card A.Index : ℝ)^(1-q) * dist (embed v ∘ x) (embed v ∘ y) ^ (q / Scaling.factor v) := by
  let q := τ/(W C+τ)
  let P := z.finiteSoft ht hw C v
  have hq : 0 < q := div_pos ht (add_pos_of_nonneg_of_pos (hw C) ht)
  have h (x y : A.Index → K) :
      P.val (A.replace x) - P.val (A.replace y) ≤
        (Fintype.card A.Index : ℝ)^(1-q) * dist (embed v ∘ x) (embed v ∘ y) ^ (q / Scaling.factor v) := by
    have hh := P.add A (x-y) y
    rw [sub_add_cancel] at hh
    refine ((sub_le_iff_le_add.mpr hh).trans (P.upper _)).trans ?_
    let d := dist (embed v ∘ x) (embed v ∘ y)
    let N := Scaled.placesNorm (ι:=C.leg) (.inr v)
    have hb : N.norm (A.replace (x-y)) ≤ d ^ (Scaling.factor v)⁻¹ := by
      refine LocalNorm.maximum_le _ _ (Real.rpow_nonneg dist_nonneg _) fun i => ?_
      have h' := dist_le_pi_dist (embed v ∘ x) (embed v ∘ y) i
      rw [dist_eq_norm,Function.comp_apply,Function.comp_apply,← map_sub,v.norm_embedding_eq] at h'
      exact Real.rpow_le_rpow (v.val.nonneg _) h' (inv_nonneg.mpr (Scaling.pos v).le)
    have he := Real.rpow_le_rpow (N.nonneg _) hb hq.le
    rw [← Real.rpow_mul (show 0 ≤ d from dist_nonneg),inv_mul_eq_div] at he
    exact mul_le_mul_of_nonneg_left he (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  dsimp only
  rw [Real.dist_eq,abs_sub_le_iff]
  exact ⟨h x y, by simpa only [dist_comm] using h y x⟩

private def softMap (A : Raw C.leg (Kv v)) (x : A.Index → K) : C(Evaluation F τ,ℝ) :=
  ⟨fun z => (z.finiteSoft ht hw C v).val ⟨A.site,x⟩, by
    have hc : Continuous (fun z : Evaluation F τ => z.price C (.inr v) ⟨A.site,x⟩) :=
      (continuous_coordinate C (.inr v) ⟨A.site,x⟩).comp (continuous_subtype_val.comp continuous_subtype_val)
    exact hc.rpow_const fun _ => .inr (inv_nonneg.mpr (add_nonneg (hw C) ht.le))⟩

private theorem exists_extension (A : Raw C.leg (Kv v)) :
    ∃ g : (A.Index → Kv v) → C(Evaluation F τ,ℝ), Continuous g ∧
      ∀ x, g (embed v ∘ x) = softMap ht hw C v A x := by
  let q := τ/(W C+τ)
  let c := (Fintype.card A.Index : ℝ)^(1-q)
  have hq : 0 < q / Scaling.factor v := div_pos (div_pos ht (add_pos_of_nonneg_of_pos (hw C) ht)) (Scaling.pos v)
  refine extend_holder _ (finite_entries v _) _ (c:=c) hq fun x y => ?_
  apply (ContinuousMap.dist_le (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    (Real.rpow_nonneg dist_nonneg _))).mpr
  exact fun z => z.holder ht hw C v ⟨A.site,x⟩ x y

/-- Exponentiated price in the original geometric units. -/
def finitePrice (A : Raw C.leg (Kv v)) : ℝ :=
  (exists_extension (F:=F) ht hw C v A).choose A.val z ^ (W C+τ)

theorem finite_map (A : Raw C.leg K) :
    z.finitePrice ht hw C v (A.mapField (embed v)) = z.price C (.inr v) A := by
  let B := A.mapField (embed v)
  change (exists_extension (F:=F) ht hw C v B).choose (embed v ∘ A.val) z ^ (W C+τ) = _
  rw [(exists_extension ht hw C v B).choose_spec.2]
  exact Real.rpow_inv_rpow (z.nonneg C (.inr v) A) (add_pos_of_nonneg_of_pos (hw C) ht).ne'

theorem finite_continuous (A : Raw C.leg (Kv v)) :
    Continuous (fun x : A.Index → Kv v => z.finitePrice ht hw C v (A.replace x)) := by
  have hc := (continuous_eval_const z).comp (exists_extension (F:=F) ht hw C v A).choose_spec.1
  exact hc.rpow_const fun _ => .inr (add_nonneg (hw C) ht.le)

theorem continuous_finitePrice (A : Raw C.leg (Kv v)) :
    Continuous (fun z : Evaluation F τ => z.finitePrice ht hw C v A) :=
  ((exists_extension (F:=F) ht hw C v A).choose A.val).continuous.rpow_const
    fun _ => .inr (add_nonneg (hw C) ht.le)

end Evaluation
end
end ZilberPink.Spectrum.Adelic
