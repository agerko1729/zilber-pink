import ZilberPink.QuotientCluster
import ZilberPink.LocalCompactInverse
import ZilberPink.LocalPeriodFibers

/-!
# Openness of regularity on a locally compact subset of the quotient

To recenter a chart, the inverse must pull back all scalar
holomorphic germs at the new center. Finitely many invariant
moments allow a common neighborhood for this test.
-/

namespace ZilberPink.Coordinates.PolarizedQuotient

open Filter Set
open scoped Topology

variable {r k : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {Γ : Subgroup (RationalChange r)} {A : Set (PolarizedQuotient w a Q Γ)}
    (hQ : ∀ e ∈ Γ, ∀ v u, pairing Q (e.l.mulVec v) (e.l.mulVec u) = pairing Q v u)
    (hI : ∀ e ∈ Γ, e.integral) {x : PolarizedQuotient w a Q Γ}
include hQ hI

theorem eventually_regularQuotient (hc : CompactGerm A x) (hr : RegularQuotient A x k) :
    ∀ᶠ y in 𝓝 x, y ∈ A → RegularQuotient A y k := by
  obtain ⟨f, g, hf, hg, hf₀, hg₀, hi, hj, ha⟩ := hr
  have hx : x ∈ A := hg₀ ▸ hi.self_of_nhds.1
  have hf' := hf.near hQ
  have hg' : ∀ᶠ t in 𝓝 0, ContinuousAt g t :=
    hc.continuous_inverse (hg₀ ▸ hg.tendsto)
      ((hf'.and hj).mono fun _ h hm => ⟨h.1.continuousWithinAt hQ hm, h.2 hm⟩) hi
  have ha' : ∀ᶠ t in 𝓝 0, ∀ v : PolarizedQuotient w a Q Γ → ℂ,
      FrameHolomorphic A (g t) v → AnalyticAt ℂ (v ∘ g) t := by
    apply eventually_analytic_pullback hQ hI hg' (hi.mono fun _ h => h.1)
    rw [hg₀]
    rintro v ⟨C, he, F, hF, h⟩
    exact ha v ⟨C, he, F, hF, h.mono fun _ h _ => h (mem_univ _)⟩
  have ht : Tendsto f (𝓝[A] x) (𝓝 0) := hf₀ ▸ (hf.continuousWithinAt hQ hx).tendsto
  have he := ht.eventually (hg'.and (hi.eventually_nhds.and ha'))
  filter_upwards [hf', hj.eventually_nhds, eventually_nhdsWithin_iff.mp he] with y hfy hj ht hm
  obtain ⟨hc, hi, ha⟩ := ht hm
  have hy := hj.self_of_nhds hm
  let s := fun t : Vec k => t + f y
  have h₀ : s 0 = f y := zero_add _
  have hs : AnalyticAt ℂ s 0 := analyticAt_id.add analyticAt_const
  have ht : Tendsto s (𝓝 0) (𝓝 (f y)) := h₀ ▸ hs.continuousAt.tendsto
  refine ⟨fun z => f z - f y, g ∘ s, hfy.comp hm (analyticAt_id.sub analyticAt_const),
    hc.comp_of_eq hs.continuousAt h₀, sub_self _, (congrArg g h₀).trans hy, ?_, ?_, ?_⟩
  · filter_upwards [ht.eventually hi] with u hu
    exact ⟨hu.1, (congrArg (· - f y) hu.2).trans (add_sub_cancel_right _ _)⟩
  · filter_upwards [hj] with z hz hm
    simpa only [Function.comp_apply, s, sub_add_cancel] using hz hm
  · intro v hv
    exact (ha v (hy.symm ▸ hv)).comp_of_eq hs h₀

end ZilberPink.Coordinates.PolarizedQuotient
