import ZilberPink.YDWeight
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-!
# Positive weak divergence on an open planar domain

Extend the functional on smooth compactly supported tests to
a positive linear functional on all compactly supported continuous
functions, and apply the Riesz--Markov--Kakutani theorem.
-/

namespace ZilberPink.Energy.Weak

open Set Metric Filter MeasureTheory Function
open scoped Classical ContDiff CompactlySupported

noncomputable section

variable {U B : Set ℂ}

private theorem compact_preimage (hB : IsCompact B) (hu : B ⊆ U) :
    IsCompact ((Subtype.val : U → ℂ) ⁻¹' B) := by
  rw [Subtype.isCompact_iff,image_preimage_eq_of_subset]
  · exact hB
  · simpa using hu

private def restrictTest (q : ℂ → ℝ) (hc : Continuous q) (hb : HasCompactSupport q) (hu : tsupport q ⊆ U) :
    C_c(U, ℝ) where
  toFun := q ∘ Subtype.val
  continuous_toFun := hc.comp continuous_subtype_val
  hasCompactSupport' := by
    apply (compact_preimage hb hu).of_isClosed_subset (isClosed_tsupport _)
    exact closure_minimal (fun x hx => subset_closure hx) ((isClosed_tsupport q).preimage continuous_subtype_val)

private def extendTest (U : Set ℂ) : C_c(U, ℝ) →ₗ[ℝ] (ℂ → ℝ) where
  toFun f x := if h : x ∈ U then f ⟨x,h⟩ else 0
  map_add' f g := by ext x; by_cases h : x ∈ U <;> simp [h]
  map_smul' a f := by ext x; by_cases h : x ∈ U <;> simp [h]

private theorem extend_restrict (q : ℂ → ℝ) (hc : Continuous q) (hb : HasCompactSupport q) (hu : tsupport q ⊆ U) :
    extendTest U (restrictTest q hc hb hu) = q := by
  funext x
  by_cases hx : x ∈ U
  · simp [extendTest,restrictTest,hx]
  · simp [extendTest,hx,image_eq_zero_of_notMem_tsupport (fun hz => hx (hu hz))]

private theorem compact_extend (f : C_c(U, ℝ)) :
    HasCompactSupport (extendTest U f) ∧ tsupport (extendTest U f) ⊆ U := by
  let B := Subtype.val '' tsupport (f : U → ℝ)
  have hc : IsCompact B := f.hasCompactSupport.image continuous_subtype_val
  have hu : B ⊆ U := by rintro _ ⟨x,_,rfl⟩; exact x.property
  have hs : tsupport (extendTest U f) ⊆ B := by
    apply closure_minimal _ hc.isClosed
    intro x hx
    by_cases hu' : x ∈ U
    · exact ⟨⟨x,hu'⟩, subset_closure (by simpa [extendTest,hu'] using hx),rfl⟩
    · exact (hx (by simp [extendTest,hu'])).elim
  exact ⟨hc.of_isClosed_subset (isClosed_tsupport _) hs,hs.trans hu⟩

private def smoothSpace (U : Set ℂ) : Submodule ℝ C_c(U, ℝ) where
  carrier := {f | ContDiff ℝ ∞ (extendTest U f)}
  zero_mem' := by
    change ContDiff ℝ ∞ (extendTest U 0)
    rw [map_zero]
    exact contDiff_const
  add_mem' := by
    intro f g hf hg
    change ContDiff ℝ ∞ (extendTest U (f+g))
    rw [map_add]
    change ContDiff ℝ ∞ (extendTest U f) at hf
    change ContDiff ℝ ∞ (extendTest U g) at hg
    exact hf.add hg
  smul_mem' := by
    intro a f hf
    change ContDiff ℝ ∞ (extendTest U (a • f))
    rw [map_smul]
    exact contDiff_const.mul hf

private theorem smooth_majorant (hU : IsOpen U) (f : C_c(U, ℝ)) :
    ∃ g : smoothSpace U, 0 ≤ g.val + f := by
  let B := Subtype.val '' tsupport (f : U → ℝ)
  have hc : IsCompact B := f.hasCompactSupport.image continuous_subtype_val
  have hu : B ⊆ U := by rintro _ ⟨x,_,rfl⟩; exact x.property
  rcases B.eq_empty_or_nonempty with h | h
  · use 0
    intro x
    have hh : x ∉ tsupport (f : U → ℝ) := fun hx => by
      have : x.val ∈ B := ⟨x,hx,rfl⟩
      rw [h] at this
      exact this
    simp [image_eq_zero_of_notMem_tsupport hh]
  obtain ⟨r,hr,hs⟩ := hc.exists_cthickening_subset_open hU hu
  obtain ⟨p,hp,hd,hn⟩ : ∃ p : ℂ → ℝ, support p = thickening r B ∧ ContDiff ℝ ∞ p ∧ range p ⊆ Icc 0 1 :=
    isOpen_thickening.exists_contDiff_support_eq
  have hb : tsupport p ⊆ cthickening r B :=
    closure_minimal (hp.subset.trans (thickening_subset_cthickening _ _)) isClosed_cthickening
  let g := restrictTest p hd.continuous (hc.cthickening.of_isClosed_subset (isClosed_tsupport _) hb) (hb.trans hs)
  have hg : g ∈ smoothSpace U := by
    change ContDiff ℝ ∞ (extendTest U g)
    rw [show extendTest U g = p from extend_restrict _ _ _ _]
    exact hd
  obtain ⟨x,hx,hmin⟩ := hc.exists_isMinOn h hd.continuous.continuousOn
  have hpos : 0 < p x := lt_of_le_of_ne (hn (mem_range_self x)).1
    (show p x ≠ 0 from hp.symm.subset (self_subset_thickening hr _ hx)).symm
  obtain ⟨M,hM⟩ := f.hasCompactSupport.exists_bound_of_continuousOn (map_continuous f).continuousOn
  let a := |M| / p x
  have ha : 0 ≤ a := div_nonneg (abs_nonneg _) hpos.le
  refine ⟨a • (⟨g,hg⟩ : smoothSpace U),fun y => ?_⟩
  change 0 ≤ a * p y.val + f y
  by_cases hy : y ∈ tsupport (f : U → ℝ)
  · have hm : |f y| ≤ |M| := (hM y hy).trans (le_abs_self M)
    have he : a * p x = |M| := div_mul_cancel₀ _ hpos.ne'
    have hh : p x ≤ p y.val := hmin (show y.val ∈ B from ⟨y,hy,rfl⟩)
    linarith [neg_le_abs (f y),mul_le_mul_of_nonneg_left hh ha]
  rw [image_eq_zero_of_notMem_tsupport hy,add_zero]
  exact mul_nonneg ha (hn (mem_range_self _)).1

/-- A nonnegative weak divergence on smooth test functions is represented by a positive measure. -/
theorem exists_divergence (hU : IsOpen U) {H : ℂ → ℂ} (hm : Measurable H)
    (hi : ∀ B, IsCompact B → B ⊆ U → IntegrableOn H B)
    (hn : ∀ q : ℂ → ℝ, ContDiff ℝ ∞ q → HasCompactSupport q → tsupport q ⊆ U →
      (∀ x, 0 ≤ q x) → (∫ x, fderiv ℝ q x (H x)) ≤ 0) :
    ∃ μ : Measure ℂ, Divergence U H μ := by
  let E := (extendTest U).comp (smoothSpace U).subtype
  have hd (q : smoothSpace U) : ContDiff ℝ ∞ (E q) := q.property
  have hc (q : smoothSpace U) : HasCompactSupport (E q) ∧ tsupport (E q) ⊆ U :=
    compact_extend q.val
  have hdiff (q : smoothSpace U) (x : ℂ) : DifferentiableAt ℝ (E q) x := (hd q).differentiable (by simp) x
  have hInt (q : smoothSpace U) : Integrable (fun x => fderiv ℝ (E q) x (H x)) := by
    have hz : support (fun x => fderiv ℝ (E q) x (H x)) ⊆ tsupport (E q) := by
      intro x hx
      by_contra he
      exact hx (by dsimp only; rw [fderiv_of_notMem_tsupport ℝ he,ContinuousLinearMap.zero_apply])
    apply (integrableOn_iff_integrable_of_support_subset hz).mp
    exact integrable_pair hU (hc q).1 (hc q).2 hm (hi _ (hc q).1 (hc q).2)
      ((hd q).of_le (show (1:ℕ∞ω) ≤ ∞ by simp)).locallyLipschitz.locallyLipschitzOn
  let D : smoothSpace U →ₗ[ℝ] ℝ := {
    toFun := fun q => -(∫ x, fderiv ℝ (E q) x (H x))
    map_add' := by
      intro f g
      rw [map_add]
      simp_rw [fderiv_add (hdiff f _) (hdiff g _),ContinuousLinearMap.add_apply]
      rw [integral_add (hInt f) (hInt g),neg_add_rev,add_comm]
    map_smul' := by
      intro a f
      rw [map_smul]
      simp_rw [fderiv_const_smul (hdiff f _) a,ContinuousLinearMap.smul_apply]
      rw [integral_smul]
      simp }
  have hp (q : smoothSpace U) (h : 0 ≤ q.val) : 0 ≤ D q := by
    apply neg_nonneg.mpr
    refine hn _ (hd q) (hc q).1 (hc q).2 fun x => ?_
    change 0 ≤ if h : x ∈ U then q.val ⟨x,h⟩ else 0
    split_ifs with hx
    · exact h ⟨x,hx⟩
    · rfl
  let d : C_c(U, ℝ) →ₗ.[ℝ] ℝ := ⟨smoothSpace U,D⟩
  let cone : ConvexCone ℝ C_c(U, ℝ) := {
    carrier := Ici 0
    smul_mem' := fun _ ha _ hf x => mul_nonneg ha.le (hf x)
    add_mem' := fun _ hf _ hg x => add_nonneg (hf x) (hg x) }
  obtain ⟨g,he,hg⟩ := riesz_extension cone d hp (smooth_majorant hU)
  let G : C_c(U, ℝ) →ₚ[ℝ] ℝ := {
    toLinearMap := g
    monotone' := by
      intro x y h
      change g x ≤ g y
      rw [← sub_nonneg,← map_sub]
      exact hg _ (sub_nonneg.mpr h) }
  letI : LocallyCompactSpace U := hU.locallyCompactSpace
  let ν := RealRMK.rieszMeasure G
  let μ := ν.map Subtype.val
  refine ⟨μ,fun B hB hu => ?_,hm,hi,fun q hq hb hu => ?_⟩
  · rw [show μ = ν.map Subtype.val from rfl,Measure.map_apply measurable_subtype_coe hB.isClosed.measurableSet]
    exact (compact_preimage hB hu).measure_ne_top
  let f := restrictTest q hq.continuous hb hu
  have he' : extendTest U f = q := extend_restrict _ _ _ _
  have hh : f ∈ smoothSpace U := by change ContDiff ℝ ∞ (extendTest U f); rwa [he']
  rw [show μ = ν.map Subtype.val from rfl,integral_map measurable_subtype_coe.aemeasurable hq.continuous.aestronglyMeasurable]
  change (∫ x, f x ∂ν) = _
  rw [RealRMK.integral_rieszMeasure]
  have heq := he (⟨f,hh⟩ : smoothSpace U)
  change G f = -(∫ x, fderiv ℝ (extendTest U f) x (H x)) at heq
  rwa [he'] at heq

/-- For locally Lipschitz functions, the distributional sign is the only extra input. -/
theorem exists_laplacian (hU : IsOpen U) {u : ℂ → ℝ} (hu : LocallyLipschitzOn U u)
    (hn : ∀ q : ℂ → ℝ, ContDiff ℝ ∞ q → HasCompactSupport q → tsupport q ⊆ U →
      (∀ x, 0 ≤ q x) → (∫ x, fderiv ℝ q x (gradient u x)) ≤ 0) :
    ∃ μ : Measure ℂ, Laplacian U u μ := by
  refine exists_divergence hU (measurable_gradient u) ?_ hn
  intro B hB hsub
  obtain ⟨K,hK⟩ := (bounds_on_compact hU hu hB hsub).1
  letI : IsFiniteMeasure (volume.restrict B) := isFiniteMeasure_restrict.mpr hB.measure_ne_top
  refine Integrable.of_bound (measurable_gradient u).aestronglyMeasurable K ?_
  filter_upwards [ae_restrict_mem hB.isClosed.measurableSet] with x hx
  rw [gradient,(InnerProductSpace.toDual ℝ ℂ).symm.norm_map]
  exact hK x hx

end
end ZilberPink.Energy.Weak
