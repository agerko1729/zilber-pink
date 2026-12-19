import ZilberPink.ADAClasses
import ZilberPink.ADAKernel

/-!
# Bounded integral Hodge classes stabilize in the marked disk

The same finite list works at every sufficiently small nonzero
parameter. Every member of the list extends across the puncture
in the middle filtration step of the untwisted frame.
-/

namespace ZilberPink.Coordinates.Variation.LogDisk

open Matrix WeightEstimate WeightDescent HodgeMinors Filter Set
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n d : ℕ} {M : ProjectiveModel X n} {V : Variation M d}
    {s : ℂ} {r : ℝ} {f : ℂ → X} {x : X} {T : RationalChange d}
    {F : V.LogDisk s r f x T} {H : ℂ → Mat d} {p : ℤ}

theorem Lift.stable_classes (h : F.Lift H) (hw : V.weight = 2*p) (K : ℝ) :
    ∃ S : Finset (Vec d), (∀ v ∈ S, F.N.mulVec v = 0 ∧ ∀ᶠ t in 𝓝 (0:ℂ), v ∈ step V.label (F.A t) p) ∧
      ∀ᶠ t in 𝓝[≠] (0:ℂ), ∀ v, v ∈ S ↔ Integral v ∧ v ∈ step V.label (F.frame t (logCoord t)) p ∧
        (pairing (V.Q x) v v).re ≤ K := by
  classical
  obtain ⟨U,hU⟩ := h.finite_classes hw K
  let S := U.filter fun v => Integral v ∧ (pairing (V.Q x) v v).re ≤ K ∧ F.N.mulVec v = 0 ∧
    ∀ᶠ t in 𝓝 (0:ℂ), v ∈ step V.label (F.A t) p
  have he (v : Vec d) : ∀ᶠ t in 𝓝[≠] (0:ℂ),
      v ∈ step V.label (F.A t) p ↔ ∀ᶠ u in 𝓝 (0:ℂ), v ∈ step V.label (F.A u) p := by
    rcases step_dichotomy F.analytic F.det V.label p v with hv|hv
    · exact (hv.filter_mono nhdsWithin_le_nhds).mono fun _ hu => iff_of_true hu hv
    have hn : ¬ ∀ᶠ u in 𝓝 (0:ℂ), v ∈ step V.label (F.A u) p := by
      intro ht
      obtain ⟨_,ha,hb⟩ := (hv.and (ht.filter_mono nhdsWithin_le_nhds)).exists
      exact ha hb
    exact hv.mono fun _ hu => iff_of_false hu hn
  refine ⟨S,fun v hv => (Finset.mem_filter.mp hv).2.2.2,?_⟩
  filter_upwards [hU,(eventually_all_finset U).mpr fun v _ => he v] with t ht he v
  constructor
  · intro hv
    obtain ⟨hv,hi,hb,hn,hs⟩ := Finset.mem_filter.mp hv
    exact ⟨hi,(kernel_step F.nilp hn ..).mpr ((he _ hv).mpr hs),hb⟩
  rintro ⟨hi,hs,hb⟩
  obtain ⟨hv,hn,_⟩ := ht _ hi hs hb
  exact Finset.mem_filter.mpr ⟨hv,hi,hb,hn,(he _ hv).mp ((kernel_step F.nilp hn ..).mp hs)⟩

end ZilberPink.Coordinates.Variation.LogDisk
