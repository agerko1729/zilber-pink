import ZilberPink.YDWeight
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.Compactness.Lindelof

/-!
# Uniqueness of the weak Laplacian on an overlap

The representing measures can be arbitrary outside the
open sets where the equations hold.
-/

namespace ZilberPink.Energy.Weak

open Set Metric MeasureTheory Filter Function
open scoped ContDiff Topology

noncomputable section

variable {U V K : Set ℂ} {μ ν : Measure ℂ}

private theorem measure_open_of_tests (hv : IsOpen V) (hs : V ⊆ K) (hk : IsCompact K)
    (hm : μ K ≠ ⊤) (hn : ν K ≠ ⊤)
    (h : ∀ q : ℂ → ℝ, ContDiff ℝ ∞ q → tsupport q ⊆ K → (∫ x, q x ∂μ) = ∫ x, q x ∂ν) :
    μ V = ν V := by
  classical
  obtain ⟨g,hg,hd,hr⟩ : ∃ g : ℂ → ℝ, support g = V ∧ ContDiff ℝ ∞ g ∧ range g ⊆ Icc 0 1 :=
    hv.exists_contDiff_support_eq
  let f (n : ℕ) (z : ℂ) := 1 - (1-g z)^n
  have hf (n : ℕ) : ContDiff ℝ ∞ (f n) := contDiff_const.sub ((contDiff_const.sub hd).pow n)
  have hf' (n : ℕ) : tsupport (f n) ⊆ K := by
    refine closure_minimal ?_ hk.isClosed
    intro x hx
    apply hs
    rw [← hg]
    exact fun he => hx (by simp [f,he])
  have hle (x : ℂ) (n : ℕ) : ‖f n x‖ ≤ 1 := by
    have hb := hr (mem_range_self x)
    have hp : 0 ≤ 1 - g x := sub_nonneg.mpr hb.2
    have hn' := pow_nonneg hp n
    have hu : (1 - g x)^n ≤ 1 := pow_le_one₀ hp (sub_le_self _ hb.1)
    rw [Real.norm_eq_abs,abs_le]
    unfold f
    constructor <;> linarith
  have hlim (x : ℂ) : Tendsto (fun n => f n x) atTop (𝓝 (V.indicator (1 : ℂ → ℝ) x)) := by
    by_cases hx : x ∈ V
    · have hb := hr (mem_range_self x)
      have hp : 0 < g x := lt_of_le_of_ne hb.1 (show g x ≠ 0 from hg.symm.subset hx).symm
      have hh := tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hb.2) (sub_lt_self _ hp)
      simpa only [indicator_of_mem hx,Pi.one_apply,sub_zero] using hh.const_sub 1
    · have he : g x = 0 := not_ne_iff.mp (fun hn' => hx (hg.subset hn'))
      simp [f,he,indicator_of_notMem hx]
  have hl (m : Measure ℂ) (hm' : m K ≠ ⊤) : Tendsto (fun n => ∫ x, f n x ∂m) atTop (𝓝 (m.real V)) := by
    letI : IsFiniteMeasure (m.restrict K) := isFiniteMeasure_restrict.mpr hm'
    have hh : Tendsto (fun n => ∫ x in K, f n x ∂m) atTop (𝓝 (∫ x in K, V.indicator (1 : ℂ → ℝ) x ∂m)) :=
      tendsto_integral_of_dominated_convergence (fun _ => 1) (fun n => (hf n).continuous.aestronglyMeasurable)
        (integrable_const _) (fun n => .of_forall fun x => hle x n) (.of_forall hlim)
    have he (n : ℕ) : (∫ x in K, f n x ∂m) = ∫ x, f n x ∂m := test_on (hf' n)
    simp_rw [he] at hh
    rwa [integral_indicator_one hv.measurableSet,measureReal_def,Measure.restrict_eq_self _ hs] at hh
  have he (n : ℕ) := h (f n) (hf n) (hf' n)
  have hl' := hl μ hm
  simp_rw [he] at hl'
  have ht := congrArg ENNReal.ofReal (tendsto_nhds_unique hl' (hl ν hn))
  simpa only [measureReal_def,ENNReal.ofReal_toReal (ne_top_of_le_ne_top hm (measure_mono hs)),
    ENNReal.ofReal_toReal (ne_top_of_le_ne_top hn (measure_mono hs))] using ht

theorem Divergence.unique_on {H G : ℂ → ℂ} (hm : Divergence U H μ) (hn : Divergence V G ν)
    {W : Set ℂ} (hW : IsOpen W) (hu : W ⊆ U) (hv : W ⊆ V) (he : EqOn H G W) :
    μ.restrict W = ν.restrict W := by
  classical
  have hh (K : Set ℂ) (hk : IsCompact K) (hs : K ⊆ W) :
      μ.restrict (interior K) = ν.restrict (interior K) := by
    have hm' := hm.finite K hk (hs.trans hu)
    have hn' := hn.finite K hk (hs.trans hv)
    letI : IsFiniteMeasure (μ.restrict (interior K)) :=
      isFiniteMeasure_restrict.mpr (ne_top_of_le_ne_top hm' (measure_mono interior_subset))
    letI : IsFiniteMeasure (ν.restrict (interior K)) :=
      isFiniteMeasure_restrict.mpr (ne_top_of_le_ne_top hn' (measure_mono interior_subset))
    refine Measure.OuterRegular.ext_isOpen fun Z hZ => ?_
    rw [Measure.restrict_apply hZ.measurableSet,Measure.restrict_apply hZ.measurableSet]
    refine measure_open_of_tests (hZ.inter isOpen_interior) (inter_subset_right.trans interior_subset) hk hm' hn'
      fun q hq ht => ?_
    have hc : HasCompactSupport q := hk.of_isClosed_subset (isClosed_tsupport _) ht
    rw [hm.parts q hq hc (ht.trans (hs.trans hu)),hn.parts q hq hc (ht.trans (hs.trans hv)),
      ← pair_on (H := H) ht,← pair_on (H := G) ht]
    exact congrArg Neg.neg (setIntegral_congr_fun hk.isClosed.measurableSet
      fun x hx => congrArg (fderiv ℝ q x) (he (hs hx)))
  have hp (x : W) : ∃ K : Set ℂ, x.val ∈ interior K ∧ IsCompact K ∧ K ⊆ W := by
    obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hW.mem_nhds x.property)
    exact ⟨closedBall x.val r,mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds _ hr),isCompact_closedBall _ _,hs⟩
  choose K hx hc hs using hp
  obtain ⟨s,hc',ht⟩ := (HereditarilyLindelofSpace.isLindelof W).elim_countable_subcover
    (fun x => interior (K x)) (fun _ => isOpen_interior)
    (fun x hx' => mem_iUnion_of_mem ⟨x,hx'⟩ (hx ⟨x,hx'⟩))
  exact Measure.restrict_congr_mono ht ((Measure.restrict_biUnion_congr hc').mpr fun x _ => hh _ (hc x) (hs x))

theorem Divergence.restrict {H : ℂ → ℂ} (h : Divergence U H μ) : Divergence U H (μ.restrict U) where
  finite := fun _ hc hs => by rw [Measure.restrict_eq_self _ hs]; exact h.finite _ hc hs
  measurable := h.measurable
  integrable := h.integrable
  parts := fun _ hd hc hs => (test_on hs).trans (h.parts _ hd hc hs)

end
end ZilberPink.Energy.Weak
