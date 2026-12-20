import ZilberPink.AndreParameters
import ZilberPink.ABZComponents

/-!
# Finiteness for regular Legendre systems with at most two independent factors
-/

namespace ZilberPink.Legendre.Factors

open Set Coordinates AffineLine PeriodSquare
noncomputable section

variable {I : Type} [Finite I] {S : ModelObj} {W : WeightedVariation S.M 1}
    {f : I → S.X → Space twice} (P : Parameters W (values f))
    (hf : ∀ i, S.M.RegularInCharts L (f i))
include P hf

theorem Parameters.finite_optima_of_domain_le_two {Y : Subvariety S.X} (ha : W.V.data.a Y ≤ 2) :
    (optima W.V.data.e (inside (Y : Set S.X))).Finite := by
  have he {Z : Subvariety S.X} (h : Z ∈ optima W.V.data.e (inside (Y : Set S.X))) (hn : Z ≠ Y) :
      2 ≤ W.V.data.a Y ∧ sdim Y ≤ sdim Z + 1 ∧ W.V.data.a Z = 0 := by
    have hl := lt_of_le_of_ne (show Z ≤ Y from h.1) hn
    have hs := sdim_strictMono S.smooth.1 hl
    have hh : W.V.data.a Z - sdim Z < W.V.data.a Y - sdim Y := h.2 Y Subset.rfl hl
    have hp : 0 ≤ W.V.data.a Z := Int.natCast_nonneg _
    omega
  by_cases hh : 2 ≤ W.V.data.a Y
  · refine ((P.finite_cm_divisors hf hh).insert Y).subset fun Z hZ => ?_
    by_cases h : Z = Y
    · exact Or.inl h
    exact Or.inr ⟨hZ.1,(he hZ h).2⟩
  exact (finite_singleton Y).subset fun Z hZ => by_contra fun hn => hh (he hZ hn).1

/-- Only the generic orbit dimensions of the components of the input matter. -/
theorem Parameters.finite_optima_of_components_le_two {A : Set S.X} (hA : IsClosed A)
    (ha : ∀ Y ∈ maximalMembers (inside A), W.V.data.a Y ≤ 2) :
    (optima W.V.data.e (inside A)).Finite := by
  letI := S.M.noetherian
  have h : FiniteWith W.V.data.e (fun _ => True) A :=
    FiniteWith.of_components hA fun Y hY =>
      ⟨P.finite_optima_of_domain_le_two hf (ha Y hY),fun _ _ => trivial⟩
  exact h.1

theorem Parameters.finiteOptima_of_domain_le_two (ha : W.V.data.a (whole S.X) ≤ 2) :
    W.V.FiniteOptima := fun _ hA =>
  P.finite_optima_of_components_le_two hf hA fun Y _ => (W.V.domain_mono (le_whole Y)).trans ha

theorem Parameters.zilberPink_of_domain_le_two (ha : W.V.data.a (whole S.X) ≤ 2) :
    Variation.PullbackZilberPink (A:=S) W.V :=
  W.V.pullbackZilberPink_iff.mpr (P.finiteOptima_of_domain_le_two hf ha)

end
end ZilberPink.Legendre.Factors
