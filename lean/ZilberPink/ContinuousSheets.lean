import ZilberPink.MomentPermutation

/-!
# Ordering a finite list continuously at a specified parameter

On a compact set of lists the moment map has compact fibers.
Every list with the same moments is a permutation of the central
list. Minimize the distance to that list to choose an ordering
continuous at the center.
-/

namespace ZilberPink.ComplexGerms

open Coordinates Filter Set
open scoped Topology

variable {k N n : ℕ} {x : Vec k} {G : Vec k → Fin N → Vec n} {K : Set (Fin N → Vec n)}

/-- Compactness and continuity of the moments suffice. No
global continuous ordering of the sheets is asserted. -/
theorem exists_reordering_of_moments (hc : IsCompact K) (hm : ∀ᶠ t in 𝓝 x, G t ∈ K)
    (ht : ContinuousAt (fun t => sheetMoments (G t)) x) :
    ∃ e : Vec k → Equiv.Perm (Fin N), e x = 1 ∧ ∀ i, ContinuousAt (fun t => G t (e t i)) x := by
  classical
  have hs (t : Vec k) : ∃ e : Equiv.Perm (Fin N), (t = x → e = 1) ∧
      ∀ f : Equiv.Perm (Fin N), dist (G t ∘ e) (G x) ≤ dist (G t ∘ f) (G x) := by
    by_cases he : t = x
    · subst t
      exact ⟨1, fun _ => rfl, fun _ => by simp⟩
    obtain ⟨e, _, hh⟩ := Finset.univ.exists_min_image
      (fun e : Equiv.Perm (Fin N) => dist (G t ∘ e) (G x)) Finset.univ_nonempty
    exact ⟨e, fun h => (he h).elim, fun f => hh f (Finset.mem_univ _)⟩
  choose e he he' using hs
  refine ⟨e, he x rfl, ?_⟩
  have h : ContinuousAt (fun t => G t ∘ e t) x := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    let U := ⋃ f : Equiv.Perm (Fin N), {v : Fin N → Vec n | dist (v ∘ f) (G x) < ε}
    have ho : IsOpen U := by
      apply isOpen_iUnion
      intro f
      exact isOpen_lt ((continuous_pi fun i => continuous_apply (f i)).dist continuous_const) continuous_const
    have hcl := ((hc.diff ho).image continuous_sheetMoments).isClosed
    have hn : sheetMoments (G x) ∉ sheetMoments '' (K \ U) := by
      rintro ⟨v, ⟨_, hv⟩, heq⟩
      obtain ⟨f, hf⟩ := exists_perm_of_sheetMoments heq.symm
      apply hv
      exact mem_iUnion.mpr ⟨f, by simpa only [mem_setOf_eq, ← hf, dist_self] using hε⟩
    filter_upwards [hm, ht.tendsto.eventually (hcl.isOpen_compl.mem_nhds hn)] with t hK hnot
    have hu : G t ∈ U := by
      by_contra hn
      exact hnot ⟨G t, ⟨hK, hn⟩, rfl⟩
    obtain ⟨f, hf⟩ := mem_iUnion.mp hu
    change dist (G t ∘ e t) (G x ∘ e x) < ε
    rw [he x rfl]
    exact (he' t f).trans_lt hf
  exact continuousAt_pi.mp h

end ZilberPink.ComplexGerms
