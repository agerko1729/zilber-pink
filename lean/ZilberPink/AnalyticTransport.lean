import ZilberPink.AnalyticZeroSet
import ZilberPink.DetectorAnalytic
import ZilberPink.FilteredDetector
import ZilberPink.LocalTensors

/-!
# Holomorphic equations for the transported containment locus

On a small enough neighborhood only finitely many integral tensors
need testing. Their negative-weight coordinates in a holomorphic frame
give finitely many systems of equations. Taking products gives one
system for their union, including when the union is empty.
-/

namespace ZilberPink.Coordinates

open Set Filter
open scoped Topology

private theorem finite_union_equations {d : ℕ} {I J : Type} [Fintype I] [Fintype J]
    (q : I → J → Vec d → ℂ) (ha : ∀ i j, AnalyticAt ℂ (q i j) 0) :
    ∃ F : Finset (Vec d → ℂ), (∀ g ∈ F, AnalyticAt ℂ g 0) ∧
      ∀ t, (∃ i, ∀ j, q i j t = 0) ↔ ∀ g ∈ F, g t = 0 := by
  classical
  let p := fun (s : I → J) (t : Vec d) => ∏ i, q i (s i) t
  refine ⟨Finset.univ.image p, ?_, ?_⟩
  · intro g hg
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hg
    exact Finset.analyticAt_fun_prod _ (fun i _ => ha i (s i))
  · intro t
    constructor
    · rintro ⟨i, hi⟩ g hg
      obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hg
      exact Finset.prod_eq_zero (Finset.mem_univ i) (hi _)
    · intro h
      by_contra hn
      push Not at hn
      choose s hs using hn
      have he := h (p s) (Finset.mem_image_of_mem p (Finset.mem_univ s))
      exact (Finset.prod_ne_zero_iff.mpr (fun i _ => hs i)) he

namespace Variation

open Tensor

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}
variable (V : Variation M r) {i x : X}

/-- This is a local analytic result. The base need not be compact. -/
theorem analytic_transported (hx : x ∈ V.patch i) :
    M.PlotAnalyticSet (V.transported i (V.markedGroup i x)) := by
  classical
  intro d f hf
  let j := f 0
  have hj : f 0 ∈ V.patch j := V.covers j
  have hp := hf.eventually_of_near (V.openPatch j _ hj)
  obtain ⟨S, hS⟩ := V.transversality j d f hf hp
  obtain ⟨b⟩ := exists_lineDetector (V.markedGroup_rational hx)
  obtain ⟨U, hU, hg⟩ := V.finite_detectors_near hf hj hx b
  let q := fun (u : ↥U) (s : Word r b.m b.k) (t : Vec d) =>
    if Tensor.weight V.weight V.label s < 0 then (rho b.m b.k (S t)⁻¹).mulVec u.val s else 0
  have ha (u : ↥U) (s : Word r b.m b.k) : AnalyticAt ℂ (q u s) 0 := by
    by_cases h : Tensor.weight V.weight V.label s < 0
    · simp only [q, h, ↓reduceIte]
      exact rho_inv_mulVec_analyticAt _ _ hS.analytic hS.flags.self_of_nhds.1 u.val s
    · simp only [q, h, ↓reduceIte]
      exact analyticAt_const
  obtain ⟨F, haF, hF⟩ := finite_union_equations q ha
  refine ⟨F, haF, ?_⟩
  filter_upwards [hg, hp, hS.flags] with t ht hpatch hflags
  rw [ht, ← hF t]
  have he (u : ↥U) : Balanced V.weight V.label (V.H j (f t)) u.val ↔
      ∀ s, q u s t = 0 := by
    unfold Tensor.Balanced
    rw [weight_zero_iff_filtered (V.polarized j _ hpatch) (hU _ u.property).real
      hflags.1 hflags.2]
    constructor
    · intro h s
      by_cases hs : Tensor.weight V.weight V.label s < 0
      · exact (if_pos hs).trans (h s hs)
      · exact if_neg hs
    · intro h s hs
      simpa only [q, if_pos hs] using h s
  constructor
  · rintro ⟨u, hu, hb⟩
    exact ⟨⟨u, hu⟩, (he ⟨u, hu⟩).mp hb⟩
  · rintro ⟨u, hu⟩
    exact ⟨u.val, u.property, (he u).mpr hu⟩

end Variation
end ZilberPink.Coordinates
