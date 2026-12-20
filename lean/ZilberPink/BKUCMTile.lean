import ZilberPink.LegendreReciprocalFinite

/-!
# The CM points of a variation need not determine germs on its source
-/

namespace ZilberPink.Legendre.Reciprocal

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates AffineLine

/-- A finite set in a complex curve cannot determine holomorphic germs
at any of its points. The coordinate difference already separates. -/
theorem finite_does_not_determine_germs {C A : Set ℂ} (hc : C.Finite)
    (ha : IsOpen A) {x : ℂ} (hx : x ∈ A) :
    ∃ f : ℂ → ℂ, AnalyticAt ℂ f x ∧ (∀ᶠ y in 𝓝 x, y ∈ C → f y = 0) ∧
      ¬ (∀ᶠ y in 𝓝[A] x, f y = 0) := by
  refine ⟨(fun y => y-x),analyticAt_id.sub analyticAt_const,?_,?_⟩
  · have hn : x ∈ (C \ {x})ᶜ := fun h => h.2 rfl
    have ht : (C \ {x}).Finite := hc.subset diff_subset
    filter_upwards [ht.isClosed.isOpen_compl.mem_nhds hn] with y hy hC
    exact sub_eq_zero.mpr (by_contra fun he => hy ⟨hC,he⟩)
  rw [nhdsWithin_eq_nhds.mpr (ha.mem_nhds hx)]
  intro h
  have he : ∀ᶠ y in 𝓝[≠] x, y-x = 0 := h.filter_mono nhdsWithin_le_nhds
  obtain ⟨_,hy,hn⟩ := (he.and self_mem_nhdsWithin).exists
  exact hn (sub_eq_zero.mp hy)

/-- Rank-zero fibers of the reciprocal Legendre pair in its line parameter. -/
def zeroPeriods : Set ℂ := coord '' {u : Line | system.pointOrbitRank u = 0}

theorem zeroPeriods_eq : zeroPeriods = coord '' simultaneous := by
  have h : {u : Line | system.pointOrbitRank u = 0} = simultaneous :=
    Set.ext fun u => left.rank_zero_pair right u
  rw [zeroPeriods,h]

/-- The simultaneous CM points are nonempty but fail the germ-determination
property. The base here is the reciprocal curve. -/
theorem zeroPeriods_germ_failure : zeroPeriods.Nonempty ∧
    ∀ x ∈ zeroPeriods, ∃ f : ℂ → ℂ, AnalyticAt ℂ f x ∧
      (∀ᶠ y in 𝓝 x, y ∈ zeroPeriods → f y = 0) ∧
      ¬ (∀ᶠ y in 𝓝[(poles : Set ℂ)ᶜ] x, f y = 0) := by
  rw [zeroPeriods_eq]
  obtain ⟨u,hu,_⟩ := two_simultaneous
  refine ⟨⟨_,u,hu,rfl⟩,?_⟩
  rintro _ ⟨v,_,rfl⟩
  exact finite_does_not_determine_germs (finite_simultaneous.image _)
    poles.finite_toSet.isClosed.isOpen_compl (coord_notMem v)

end
end ZilberPink.Legendre.Reciprocal
