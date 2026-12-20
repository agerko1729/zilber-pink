import ZilberPink.SlopeMonodromyOptimal
import ZilberPink.ZariskiSamplesRestrictions

/-!
# Choosing a countable dense subset of minimal slope
-/

namespace ZilberPink.Coordinates.JointGrowth

open Set
noncomputable section
variable {B : ModelObj} {w : ℤ} (W : WeightedVariation B.M w) {Y : Subvariety B.X} {S : Set B.X}

theorem nonempty_of_dense (h : (Y : Set B.X) ⊆ closure S) : S.Nonempty := by
  obtain ⟨x,hx⟩ := Y.isIrreducible.1
  obtain ⟨y,_,hy⟩ := mem_closure_iff.mp (h hx) univ isOpen_univ (mem_univ _)
  exact ⟨y,hy⟩

theorem exists_minimal_slope (h : (Y : Set B.X) ⊆ closure S) :
    ∃ T ⊆ S, T.Countable ∧ (Y : Set B.X) ⊆ closure T ∧
      ∀ U ⊆ T, (Y : Set B.X) ⊆ closure U → slope W T ≤ slope W U := by
  let P : Set ℤ := {b | ∃ T ⊆ S, T.Countable ∧ (Y : Set B.X) ⊆ closure T ∧ slope W T = b}
  have hp : P.Nonempty := by
    obtain ⟨T,hT,hc,he⟩ := ZariskiSamples.countable_subset B S
    exact ⟨_,T,hT,hc,he.symm ▸ h,rfl⟩
  have hb : BddBelow P := by
    refine ⟨0,?_⟩
    rintro _ ⟨T,_,_,hT,rfl⟩
    exact slope_nonneg W T (nonempty_of_dense hT)
  obtain ⟨T,hT,hc,hd,he⟩ := Int.csInf_mem hp hb
  refine ⟨T,hT,hc,hd,fun U hu hd' => ?_⟩
  rw [he]
  exact csInf_le hb ⟨U,hu.trans hT,hc.mono hu,hd',rfl⟩

theorem dense_gain (h : (Y : Set B.X) ⊆ closure S)
    (hm : ∀ U ⊆ S, (Y : Set B.X) ⊆ closure U → slope W S ≤ slope W U) (L : List B.X) :
    (Y : Set B.X) ⊆ closure {x ∈ S | slope W S ≤ gain W L x} := by
  let U := {x ∈ S | gain W L x < slope W S}
  let T := {x ∈ S | slope W S ≤ gain W L x}
  have hu : (Y : Set B.X) ⊆ closure U ∪ closure T := by
    rw [← closure_union]
    apply h.trans (closure_mono ?_)
    intro x hx
    exact (lt_or_ge (gain W L x) (slope W S)).imp (fun h' => ⟨hx,h'⟩) (fun h' => ⟨hx,h'⟩)
  rcases isPreirreducible_iff_isClosed_union_isClosed.mp Y.isIrreducible.2 _ _ isClosed_closure isClosed_closure hu with hh | hh
  · have hs := nonempty_of_dense hh
    obtain ⟨x,hx,he⟩ := width_attained W U hs L
    exact (not_le.mpr hx.2 ((hm U (fun _ hv => hv.1) hh).trans ((slope_le_width W U hs L).trans_eq he.symm))).elim
  exact hh

end
end ZilberPink.Coordinates.JointGrowth
