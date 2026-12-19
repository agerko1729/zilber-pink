import ZilberPink.AAQLift
import ZilberPink.AAQScale
import ZilberPink.AAOSeparated

/-!
# Separated tests on arithmetic components

A sufficiently large budget bounds both the equations
defining a component on one chart and the individual tests
on every chart. The exponent is uniform in the component.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Filter Set MvPolynomial Precision Separation
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}
    {L : Ultrafilter ℕ} {u : ℕ → ℕ} {Z : ℕ → Subvariety X} {j : Fin n}

variable [IrreducibleSpace X]

theorem StableOverAlgebraics.exists_separated_tests (hM : M.StableOverAlgebraics) :
    ∃ c : ℕ, ∀ᶠ k : ℕ in atTop, ∀ Y ∈ M.chartBounded k, ∃ x, M.SeparatedTests Y k ((k : ℝ)^c) x := by
  classical
  apply M.uniform_exponent
  intro L u k Z hu hk hZ
  choose i E hne hE hc using (show ∀ a, ∃ (j : Fin n) (F : Finset (JetRing n)),
    (∃ y ∈ (Z a : Set X), M.rep y j ≠ 0) ∧ (∀ p ∈ F, p ∈ tests (Fin n) (k a)) ∧
      Z a ∈ maximalMembers (inside (M.chartCut j F)) from hZ)
  have hj : ∀ᶠ a in (L : Filter ℕ), ∃ j, i a = j := .of_forall fun a => ⟨i a,rfl⟩
  obtain ⟨j,hj⟩ := Ultrafilter.eventually_exists_iff.mp hj
  have hm : ∀ᶠ a in (L : Filter ℕ), Z a ∈ maximalMembers (inside (M.chartCut j (E a))) :=
    hj.mono fun a ha => ha ▸ hc a
  obtain ⟨x,hx⟩ := M.exists_avoidsTests (u := u) (j := j) (Z := Z) (hj.mono fun a ha => ha ▸ hne a)
  obtain ⟨N⟩ := Locus.exists_maximalSystem hu (M.chart j ∘ x)
  obtain ⟨y,C,hy,hb⟩ := N.exists_separated_lift hu
  exact ⟨C,M.separated_of_lift hu hM hk (lowHeightList_of_tests hu hk (.of_forall hE)) hm hx N hy hb⟩

end
end ZilberPink.Coordinates.ProjectiveModel
