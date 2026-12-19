import ZilberPink.AAQGeneric
import ZilberPink.AAEGraph

/-!
# Exact low equations at the initial base samples

If the cost in the chosen chart is subpower in the auxiliary
scale, the implicit component at an avoiding sample is
the original subvariety. No gap or size estimate at the sample
is used in this identification.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Filter Set MvPolynomial Precision Separation
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}
    {L : Ultrafilter ℕ} {u : ℕ → ℕ} {Z : ℕ → Subvariety X} {j : Fin n}

variable {x : ℕ → X} (h : M.AvoidsTests L u j Z x) (N : Locus.MaximalSystem L u (M.chart j ∘ x))

include h in
theorem AvoidsTests.contained :
    ∀ᶠ a in (L : Filter ℕ), Z a ∈ inside (M.chartCut j (N.equations a)) := by
  have he (i) := (N.system.low i).eventually_tests
  filter_upwards [h.test, N.system.zero,eventually_all.mpr he] with a ht hz he' y hy hyj
  apply (N.equations_iff a _).mpr
  intro i hi
  exact (M.mem_chartIdeal _ _ _).mp (ht _ (he' i) (hz i hi)) y hy hyj

include h in
theorem AvoidsTests.component (hu : Tendsto u (L : Filter ℕ) atTop)
    {E : ℕ → Finset (JetRing n)} (hE : LowHeightList L u E)
    (hm : ∀ᶠ a in (L : Filter ℕ), Z a ∈ maximalMembers (inside (M.chartCut j (E a)))) :
    ∀ᶠ a in (L : Filter ℕ), Z a ∈ maximalMembers (inside (M.chartCut j (N.equations a))) := by
  have hv : ∀ᶠ a in (L : Filter ℕ), ∀ q ∈ E a, ∀ᶠ w in 𝓝 (M.chart j (x a)),
      (∀ i ∈ N.s, eval w (N.p a i) = 0) → eval w q = 0 := by
    apply hE.eventually_all
    intro q hq hs
    apply N.local_zero hu q hq
    filter_upwards [hm,h.mem] with a ha hx
    rcases hs a with ht | ht
    · exact ha.1 hx.1 hx.2 _ ht
    rw [ht,map_zero]
  filter_upwards [hv,hm,h.mem,h.contained N] with a hv hm hx hz
  refine ⟨hz,fun W hW hlt => hm.2 W ?_ hlt⟩
  intro t ht htj p hp
  have hh : (W : Set X) ⊆ {y | M.rep y j ≠ 0 → eval (M.chart j y) p = 0} := by
    apply M.subset_closed_of_near (M.isClosed_chart_equation j p) (hlt.le hx.1)
    exact ⟨j,hx.2,_,hv p hp,fun y hy hw hy' _ => hw ((N.equations_iff a _).mp (hW hy' hy))⟩
  exact hh ht htj

include h in
theorem AvoidsTests.prime_eq [IrreducibleSpace X] (hu : Tendsto u (L : Filter ℕ) atTop)
    (hM : M.StableOverAlgebraics) {E : ℕ → Finset (JetRing n)} (hE : LowHeightList L u E)
    (hm : ∀ᶠ a in (L : Filter ℕ), Z a ∈ maximalMembers (inside (M.chartCut j (E a)))) :
    ∀ᶠ a in (L : Filter ℕ), (N.prime a).asIdeal = M.chartIdeal j (Z a : Set X) := by
  let B : BaseLocus (M := M) L u j Z x := ⟨N,Z,h.component N hu hE hm,.of_forall fun _ => le_rfl⟩
  exact B.prime_ideal_eq_of_mem h.mem hu hM

end
end ZilberPink.Coordinates.ProjectiveModel
