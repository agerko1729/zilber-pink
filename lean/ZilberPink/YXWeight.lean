import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Complex.Basic

/-!
# Smooth weights for two open charts

Each weight vanishes on a neighborhood of every
ordinary point outside its chart. The weights need
not sum to one.
-/

namespace ZilberPink.Energy.Cut

open Set Filter
open scoped Topology

structure Weight (U V : Set ℂ) where
  f : ℂ → ℝ
  smooth : ContDiff ℝ 1 f
  nn : ∀ z, 0 ≤ f z
  off : ∀ z ∈ U, z ∉ V → ∀ᶠ w in 𝓝 z, f w = 0

private theorem positive_support {S : Set ℂ} (hs : IsOpen S) :
    ∃ f : ℂ → ℝ, ContDiff ℝ 1 f ∧ (∀ z, 0 ≤ f z) ∧ ∀ z, 0 < f z ↔ z ∈ S := by
  obtain ⟨f, he, hf, hr⟩ := hs.exists_contDiff_support_eq (n := 1)
  have hn (z : ℂ) := (hr (mem_range_self z)).1
  refine ⟨f, hf, hn, fun z => ?_⟩
  rw [← he]
  exact ⟨fun h => h.ne', fun h => lt_of_le_of_ne' (hn z) h⟩

private theorem shrink {U S : Set ℂ} {f g : ℂ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (ho : ∀ z ∈ U, z ∉ S → 2 * f z < g z) :
    ∃ w : Weight U S, ∀ z, 0 < w.f z ↔ g z < 2 * f z := by
  have hc : Continuous (fun z => 2 * f z) := continuous_const.mul hf
  obtain ⟨w, hw, hn, he⟩ := positive_support (isOpen_lt hg hc)
  refine ⟨⟨w, hw, hn, fun z hz h => ?_⟩, he⟩
  filter_upwards [(isOpen_lt hc hg).mem_nhds (ho z hz h)] with q hq
  exact le_antisymm (le_of_not_gt fun h => hq.not_gt ((he q).mp h)) (hn q)

theorem weights {U S T : Set ℂ} (hs : IsOpen S) (ht : IsOpen T) (hu : U ⊆ S ∪ T) :
    ∃ (a : Weight U S) (b : Weight U T), ∀ z ∈ U, 0 < a.f z ∨ 0 < b.f z := by
  obtain ⟨f, hf, _, he⟩ := positive_support hs
  obtain ⟨g, hg, _, hk⟩ := positive_support ht
  have hp (z : ℂ) (hz : z ∈ U) : 0 < f z ∨ 0 < g z := by rw [he, hk]; exact hu hz
  have hf₀ (z : ℂ) (hz : z ∈ U) (h : z ∉ S) : 2 * f z < g z := by
    have hn := mt (he z).mp h
    linarith only [le_of_not_gt hn, (hp z hz).resolve_left hn]
  have hg₀ (z : ℂ) (hz : z ∈ U) (h : z ∉ T) : 2 * g z < f z := by
    have hn := mt (hk z).mp h
    linarith only [le_of_not_gt hn, (hp z hz).resolve_right hn]
  obtain ⟨a, ha⟩ := shrink hf.continuous hg.continuous hf₀
  obtain ⟨b, hb⟩ := shrink hg.continuous hf.continuous hg₀
  refine ⟨a, b, fun z hz => ?_⟩
  rw [ha, hb]
  rcases hp z hz with h | h <;> by_contra! hg₁ <;> linarith only [h, hg₁.1, hg₁.2]

end ZilberPink.Energy.Cut
