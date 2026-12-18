import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Convex.Basic
import ZilberPink.ComplexGerms

/-!
# Generic validity near a point

A test holds generically if it holds on a neighborhood after
removing the zeros of a single nonzero holomorphic germ.
-/

namespace ZilberPink.ComplexGerms

open Filter Set
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {x : E} {f : E → ℂ}

theorem eventually_nontrivial (hf : AnalyticAt ℂ f x) (h : ∃ᶠ y in 𝓝 x, f y ≠ 0) :
    ∀ᶠ y in 𝓝 x, ∃ᶠ z in 𝓝 y, f z ≠ 0 := by
  letI := NormedSpace.restrictScalars ℝ ℂ E
  obtain ⟨r, hr, ha⟩ := Metric.mem_nhds_iff.mp hf.eventually_analyticAt
  have hd : AnalyticOnNhd ℂ f (Metric.ball x r) := ha
  filter_upwards [Metric.ball_mem_nhds x hr] with y hy
  by_contra! hn
  have he := hd.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    (convex_ball x r).isPreconnected hy hn
  obtain ⟨z, hz, hm⟩ := (h.and_eventually (Metric.ball_mem_nhds x hr)).exists
  exact hz (he hm)

private theorem nontrivial_mul {g : E → ℂ} (hf : AnalyticAt ℂ f x)
    (hg : AnalyticAt ℂ g x) (h : ∃ᶠ y in 𝓝 x, f y ≠ 0) (k : ∃ᶠ y in 𝓝 x, g y ≠ 0) :
    ∃ᶠ y in 𝓝 x, f y * g y ≠ 0 := by
  by_contra! he
  obtain ⟨y, hy, ha, hb, hc⟩ := (h.and_eventually
    (hf.eventually_analyticAt.and ((eventually_nontrivial hg k).and (eventually_eventually_nhds.mpr he)))).exists
  obtain ⟨z, hz, hne, heq⟩ := (hb.and_eventually ((ha.continuousAt.eventually_ne hy).and hc)).exists
  exact mul_ne_zero hne hz heq

/-- The generic neighborhood filter in complex coordinate space. -/
def generic (x : E) : Filter E where
  sets := {S | ∃ f : E → ℂ, AnalyticAt ℂ f x ∧ (∃ᶠ y in 𝓝 x, f y ≠ 0) ∧
    ∀ᶠ y in 𝓝 x, f y ≠ 0 → y ∈ S}
  univ_sets := ⟨fun _ => 1, analyticAt_const, by simp, by simp⟩
  sets_of_superset := by
    rintro _ _ ⟨f, hf, hn, he⟩ h
    exact ⟨f, hf, hn, he.mono fun _ h' hk => h (h' hk)⟩
  inter_sets := by
    rintro _ _ ⟨f, hf, hn, he⟩ ⟨g, hg, hk, hh⟩
    refine ⟨fun y => f y * g y, hf.mul hg, nontrivial_mul hf hg hn hk, ?_⟩
    filter_upwards [he, hh] with y hy hy' h
    exact ⟨hy (left_ne_zero_of_mul h), hy' (right_ne_zero_of_mul h)⟩

theorem generic_le_nhds : generic x ≤ 𝓝 x :=
  fun _ h => ⟨fun _ => 1, analyticAt_const, by simp, mem_of_superset h fun _ hy _ => hy⟩

instance : NeBot (generic x) := by
  refine neBot_iff.mpr fun he => ?_
  have hh : ∅ ∈ generic x := by rw [he]; exact mem_bot
  obtain ⟨f, _, hf, hk⟩ := hh
  obtain ⟨y, hy, hk⟩ := (hf.and_eventually hk).exists
  exact hk hy

theorem eventually_generic_iff {P : E → Prop} :
    (∀ᶠ y in generic x, P y) ↔
      ∃ f : E → ℂ, AnalyticAt ℂ f x ∧ (∃ᶠ y in 𝓝 x, f y ≠ 0) ∧
        ∀ᶠ y in 𝓝 x, f y ≠ 0 → P y := Iff.rfl

theorem eventually_nhds_of_generic {P : E → Prop} (h : ∀ᶠ y in generic x, P y) :
    ∀ᶠ y in generic x, ∀ᶠ z in 𝓝 y, P z := by
  obtain ⟨f, ha, hn, hh⟩ := h
  refine ⟨f, ha, hn, ?_⟩
  filter_upwards [ha.eventually_analyticAt, eventually_eventually_nhds.mpr hh] with y hy he hne
  exact (hy.continuousAt.eventually_ne hne).mp he

theorem eventually_generic_near {P : E → Prop} (h : ∀ᶠ y in generic x, P y) :
    ∀ᶠ y in 𝓝 x, ∀ᶠ z in generic y, P z := by
  obtain ⟨f, ha, hn, hh⟩ := h
  filter_upwards [ha.eventually_analyticAt, eventually_nontrivial ha hn,
    eventually_eventually_nhds.mpr hh] with y hy hn' he
  exact ⟨f, hy, hn', he⟩

theorem ConstructibleAt.generic_dichotomy {S : Set E} (h : ConstructibleAt S x) :
    S ∈ generic x ∨ Sᶜ ∈ generic x := by
  induction h with
  | @zero f x hf =>
      by_cases hn : ∀ᶠ y in 𝓝 x, f y = 0
      · exact Or.inl (generic_le_nhds hn)
      · right
        exact ⟨f, hf, not_eventually.mp hn, .of_forall (fun _ h => h)⟩
  | union _ _ hs ht =>
      rcases hs with hs | hs
      · exact Or.inl (mem_of_superset hs subset_union_left)
      rcases ht with ht | ht
      · exact Or.inl (mem_of_superset ht subset_union_right)
      exact Or.inr (compl_union _ _ ▸ inter_mem hs ht)
  | compl _ ih =>
      simpa only [compl_compl] using ih.symm
  | congr _ he ih =>
      have hk := he.filter_mono generic_le_nhds
      exact ih.imp (fun h => by filter_upwards [h, hk] with y hy h; exact h.mp hy)
        (fun h => by filter_upwards [h, hk] with y hy h; exact h.not.mp hy)

theorem ConstructibleAt.generic_compl {S : Set E} (h : ConstructibleAt S x)
    (hn : interior S = ∅) : Sᶜ ∈ generic x := by
  refine h.generic_dichotomy.resolve_left fun hh => ?_
  obtain ⟨y, hy⟩ := (eventually_nhds_of_generic (P := (· ∈ S)) hh).exists
  have he : y ∈ interior S := mem_interior_iff_mem_nhds.mpr hy
  rw [hn] at he
  exact he

end ZilberPink.ComplexGerms
