import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Topology.Baire.Lemmas

/-!
# Extension from eventual omission of each scalar value

Open mapping and the Baire theorem supply an omitted open
disk. Its center then gives a bounded reciprocal.
-/

namespace ZilberPink.Coordinates.WeightedDisk

open Set Filter Metric
open scoped Topology

variable {R : ℝ} {f : ℂ → ℂ}

private def disk (R : ℝ) : Set ℂ := ball 0 R \ {0}

private theorem connected (hp : 0 < R) : IsPreconnected (disk R) := by
  have he : disk R = Complex.exp '' {w : ℂ | w.re < Real.log R} := by
    ext t
    constructor
    · intro h
      have hn : t ≠ 0 := h.2
      have hh : ‖t‖ < R := by simpa using h.1
      refine ⟨Complex.log t,?_,Complex.exp_log hn⟩
      simpa only [mem_setOf_eq,Complex.log_re] using Real.log_lt_log (norm_pos_iff.mpr hn) hh
    rintro ⟨w,hw,rfl⟩
    refine ⟨?_,Complex.exp_ne_zero _⟩
    have he := Real.exp_lt_exp.mpr hw
    simpa [Complex.norm_exp,Real.exp_log hp] using he
  rw [he]
  exact (convex_halfSpace_re_lt _).isPreconnected.image _ Complex.continuous_exp.continuousOn

private theorem disk_nhds (hp : 0 < R) : disk R ∈ 𝓝[≠] (0:ℂ) :=
  inter_mem (nhdsWithin_le_nhds (ball_mem_nhds 0 hp)) self_mem_nhdsWithin

theorem exists_omitted_disk (ha : ∀ᶠ t in 𝓝[≠] (0:ℂ), AnalyticAt ℂ f t)
    (hv : ∀ c, ∀ᶠ t in 𝓝[≠] (0:ℂ), f t ≠ c) :
    ∃ (c : ℂ) (ε : ℝ), 0 < ε ∧ ∀ᶠ t in 𝓝[≠] (0:ℂ), ε ≤ ‖f t - c‖ := by
  obtain ⟨R,hR,hr⟩ := Metric.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp ha)
  have hA : AnalyticOnNhd ℂ f (disk R) := fun _ ht => hr ht.1 ht.2
  rcases hA.is_constant_or_isOpen (connected hR) with ⟨c,hc⟩ | ho
  · obtain ⟨t,ht,ht'⟩ := ((hv c).and (disk_nhds hR)).exists
    exact (ht (hc t ht')).elim
  let r := fun n : ℕ => min R (1 / ((n:ℝ) + 1))
  have hp (n) : 0 < r n := lt_min hR (by positivity)
  have hu (n) : IsOpen (f '' disk (r n)) :=
    ho _ (fun _ h => ⟨ball_subset_ball (min_le_left _ _) h.1,h.2⟩) (isOpen_ball.sdiff isClosed_singleton)
  have hn : ¬ ∀ n, Dense (f '' disk (r n)) := by
    intro hd
    obtain ⟨c,hc⟩ := (dense_iInter_of_isOpen hu hd).nonempty
    obtain ⟨δ,hδ,hδ'⟩ := Metric.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp (hv c))
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt hδ
    obtain ⟨t,ht,he⟩ := mem_iInter.mp hc n
    exact hδ' (ball_subset_ball ((min_le_right _ _).trans hn.le) ht.1) ht.2 he
  obtain ⟨n,hn⟩ := not_forall.mp hn
  obtain ⟨c,hc⟩ := not_forall.mp hn
  obtain ⟨ε,hε,hc'⟩ := Metric.mem_nhds_iff.mp (isClosed_closure.isOpen_compl.mem_nhds hc)
  refine ⟨c,ε,hε,?_⟩
  filter_upwards [disk_nhds (hp n)] with t ht
  exact le_of_not_gt fun hh => hc' (by simpa [dist_eq_norm] using hh) (subset_closure ⟨t,ht,rfl⟩)

private theorem meromorphic_bounded {C : ℝ} (ha : ∀ᶠ t in 𝓝[≠] (0:ℂ), AnalyticAt ℂ f t)
    (hb : ∀ᶠ t in 𝓝[≠] (0:ℂ), ‖f t‖ ≤ C) : MeromorphicAt f 0 := by
  have hc : ContinuousAt (fun t => t * f t) 0 := by
    rw [continuousAt_iff_punctured_nhds,zero_mul,tendsto_zero_iff_norm_tendsto_zero]
    have hp : ContinuousAt (fun t : ℂ => ‖t‖ * C) 0 := continuousAt_id.norm.mul continuousAt_const
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      (by simpa using hp.tendsto.mono_left nhdsWithin_le_nhds)
    filter_upwards [hb] with t ht
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left ht (norm_nonneg _)
  have hh := Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
    (ha.mono fun _ h => (analyticAt_id.fun_mul h).differentiableAt) hc
  exact ⟨1,by simpa [smul_eq_mul] using hh⟩

theorem meromorphic_of_dichotomy (ha : ∀ᶠ t in 𝓝[≠] (0:ℂ), AnalyticAt ℂ f t)
    (h : ∀ c, (∀ᶠ t in 𝓝[≠] (0:ℂ), f t = c) ∨ (∀ᶠ t in 𝓝[≠] (0:ℂ), f t ≠ c)) :
    MeromorphicAt f 0 := by
  by_cases hc : ∃ c, ∀ᶠ t in 𝓝[≠] (0:ℂ), f t = c
  · obtain ⟨c,hc⟩ := hc
    exact (MeromorphicAt.const c 0).congr (hc.mono fun _ he => he.symm)
  have hv := fun c => (h c).resolve_left fun he => hc ⟨c,he⟩
  obtain ⟨c,ε,hε,he⟩ := exists_omitted_disk ha hv
  have hh : MeromorphicAt (fun t => (f t - c)⁻¹) 0 := by
    apply meromorphic_bounded (C := ε⁻¹)
    · filter_upwards [ha,hv c] with t ht ht'
      exact (ht.sub analyticAt_const).inv (sub_ne_zero.mpr ht')
    filter_upwards [he] with t ht
    rw [norm_inv]
    exact inv_anti₀ hε ht
  exact (hh.inv.add (MeromorphicAt.const c 0)).congr (Eventually.of_forall fun _ => by simp)

end ZilberPink.Coordinates.WeightedDisk
