import ZilberPink.BKUFieldCharacter
import ZilberPink.BKUFieldMatching
import ZilberPink.AALGraph

/-!
# What the two first-order tests say at an algebraic point
-/

namespace ZilberPink.Coordinates.Variation.ArithmeticPatch

open Function Set Filter
open scoped Topology
noncomputable section

open CovariantRow
variable {X : Type} [TopologicalSpace X] [T1Space X] [IrreducibleSpace X]
    {n r s : ℕ} {M : ProjectiveModel X n} {hM : M.StableOverAlgebraics}
    {x : X} {L : M.ImmersedPlot (whole X) x s} {V : Variation M r}
    (D : V.ArithmeticPatch L) (P : ProjectiveModel.FieldProjection hM L)
    {u : Vec r}

/-- The existential matching is automatic. It gives no height or
algebraicity information about the transported column. -/
theorem firstOrderMatch_of_algebraic (hx : M.AlgebraicPoint x) : D.FirstOrderMatch P u := by
  have hj : M.rep x L.j ≠ 0 := by simpa only [L.center] using L.chart.self_of_nhds
  intro ε hε
  filter_upwards [P.C.coords] with t hc h
  obtain ⟨σ,he⟩ := h
  rw [P.C.center] at he
  have hs : P.C.g t = M.chart L.j x := he.trans (funext fun i => σ.fix (hM.chart_algebraic hx hj i))
  have ht : t = 0 := by
    rw [hs] at hc
    exact add_left_cancel (hc.symm.trans (add_zero _).symm)
  subst t
  refine ⟨1,rfl,1,?_⟩
  change dist (D.transported P u 0) (1 • D.transported P u 0) ≤ _
  simp

theorem firstOrderReal_iff_of_algebraic (hx : M.AlgebraicPoint x) (hu : star u = u) :
    D.FirstOrderReal P u ↔ ∀ j, IsAlgebraic ℚ (D.transported P u 0 j) := by
  have hj : M.rep x L.j ≠ 0 := by simpa only [L.center] using L.chart.self_of_nhds
  have ha (k j) : AnalyticAt ℂ (fun t => (D.c ∘ P.f) t k j) 0 :=
    (D.analytic k j).comp_of_eq P.analytic P.origin
  have hi : ((D.c ∘ P.f) 0).det ≠ 0 := by simpa only [Function.comp_apply,P.origin] using D.invertible
  exact FieldTransport.firstOrderReal_iff_algebraic_column ha hi hu (hM.chart_algebraic hx hj)
end
end ZilberPink.Coordinates.Variation.ArithmeticPatch
