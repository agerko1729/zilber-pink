import ZilberPink.ClosedAtypicalComponents
import ZilberPink.ArcResolutionDone

/-!
# Properness and closedness of the algebraic atypical locus
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace Variation.AlgebraicPeriodFactor

variable {B : ModelObj} {r : ℕ} {V : Variation B.M r} {z : B.X}
  {Γ : Subgroup (RationalChange r)} {hg : V.monodromyGroup z ≤ Γ}
  {T : Type} [TopologicalSpace T] [IrreducibleSpace T] {m : ℕ}
  {N : ProjectiveModel T m} (F : V.AlgebraicPeriodFactor B.smooth hg N)

theorem countable_atypical : (V.algebraicAtypical F.regular).Countable := by
  have h : V.pathSpecial.Countable := by
    rw [V.pathSpecial_eq_smooth B.smooth]
    exact V.countable_special_smooth B.smooth (V.closedTransported B.smooth)
  exact h.mono (fun _ hY => hY.1)

theorem whole_not_atypical (hd : DenseRange F.f) : whole B.X ∉ V.algebraicAtypical F.regular := by
  rintro ⟨_,h⟩
  rw [F.regular.imageClosure_whole hd] at h
  rcases h with h | h
  · exact lt_irrefl _ h
  apply N.closure_coordinateSingular_ne_univ
  apply univ_subset_iff.mp
  intro t _
  obtain ⟨j,hj⟩ : ∃ j, N.rep t j ≠ 0 := by
    by_contra! he
    exact N.nonzero t (funext he)
  exact subset_closure ((N.mem_coordinateSingular_iff_not_regularLocalRing hj).mpr (h t (mem_univ t) j hj))

/-- Proper as a subset. No assertion of non-density is made here. -/
theorem atypical_ne_univ (hd : DenseRange F.f) : locus (V.algebraicAtypical F.regular) ≠ univ := by
  intro he
  obtain ⟨Y,hY,hy⟩ := covered_by_one B (F.countable_atypical (B:=B)) (Y:=whole B.X)
    (he.symm ▸ subset_univ _)
  exact F.whole_not_atypical (B:=B) hd ((le_antisymm (le_whole _) hy) ▸ hY)

theorem closed_atypical_iff : IsClosed (locus (V.algebraicAtypical F.regular)) ↔
    FiniteLocus (V.algebraicAtypical F.regular) :=
  ⟨fun h => finiteLocus_of_finite_max B.smooth.1 _
    ((closed_locus_iff_finite B (F.countable_atypical (B:=B))).mp h).finite_maximal,fun h => h.2.2⟩

end Variation.AlgebraicPeriodFactor

end
end ZilberPink.Coordinates
