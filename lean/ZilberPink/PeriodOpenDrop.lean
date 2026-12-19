import ZilberPink.PeriodSliceInduction
import ZilberPink.PeriodOrderMoving

/-!
# An orbit codimension bound for all subvarieties meeting one nonempty open set
-/

namespace ZilberPink.Coordinates.Variation

open Function Set Filter
open scoped Topology
noncomputable section

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T]
  {n m r : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel T m}
  {Γ : Subgroup (RationalChange r)}

variable [IrreducibleSpace X] {V : Variation M r} {x z : X}

/-- The dimension of the orbit drops by at most the source
codimension for every subvariety meeting the same Zariski open. -/
def OpenOrbitBound (V : Variation M r) : Prop :=
  ∃ U : Set X, IsOpen U ∧ U.Nonempty ∧ ∀ Y : Subvariety X, ((Y : Set X) ∩ U).Nonempty →
    V.data.a (whole X) - V.data.a Y ≤ sdim (whole X) - sdim Y

theorem openOrbitBound_of_numerical_nondense (hs : M.Smooth)
    (h : closure (locus V.data.numerical) ≠ univ) : V.OpenOrbitBound := by
  obtain ⟨U,hu,hn,he⟩ := V.open_without_source_drop hs h
  refine ⟨U,hu,hn,fun Y hY => ?_⟩
  have hr := he Y hY
  change V.data.a (whole X) - sdim (whole X) ≤ V.data.a Y - sdim Y at hr
  omega

theorem OpenOrbitBound.nondense (h : V.OpenOrbitBound) (he : V.data.p (whole X) = sdim (whole X)) :
    closure (locus V.data.numerical) ≠ univ := by
  obtain ⟨U,hu,⟨x,hx⟩,hb⟩ := h
  have ht : locus V.data.numerical ⊆ Uᶜ := by
    intro y hy hy'
    obtain ⟨Y,hY,hy⟩ := mem_iUnion₂.mp hy
    have hr := hb Y ⟨y,hy,hy'⟩
    have hl : V.data.δ Y < V.data.δ (whole X) := hY.2
    have hp := V.period_le_sdim Y
    unfold Data.δ at hl
    omega
  exact fun e => closure_minimal ht hu.isClosed_compl (e.symm ▸ mem_univ x) hx

variable {s : ℕ} {W : Variation M s}

theorem OpenOrbitBound.shift (h : V.OpenOrbitBound) {c : ℤ}
    (he : ∀ Y, W.data.a Y = V.data.a Y + c) : W.OpenOrbitBound := by
  obtain ⟨U,hu,hn,hh⟩ := h
  refine ⟨U,hu,hn,fun Y hY => ?_⟩
  rw [he,he,add_sub_add_right_eq_sub]
  exact hh Y hY

theorem OpenOrbitBound.representation (h : V.OpenOrbitBound) (hs : M.Smooth)
    (he : V.LocalHodgeRepresentation W) : W.OpenOrbitBound := by
  obtain ⟨U,hu,hn,hh⟩ := h
  refine ⟨U,hu,hn,fun Y hY => ?_⟩
  have hr := hh Y hY
  have hi := he.increment hs (le_whole Y)
  omega
end
end ZilberPink.Coordinates.Variation
