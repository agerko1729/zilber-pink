import ZilberPink.AAQChart
import ZilberPink.AAEGraph

/-!
# Recovering an arithmetic component in any standard chart

Homogenization transfers a defining list at a quadratic
cost. A base locus in a larger scale then recovers the
sampled arithmetic subvariety itself.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Filter Set MvPolynomial Precision Separation
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] {n : ℕ} (M : ProjectiveModel X n)
    {L : Ultrafilter ℕ} {u : ℕ → ℕ} {Z : ℕ → Subvariety X} {j : Fin n}

def chartRelations (Y : Subvariety X) (j : Fin n) (k : ℕ) : Finset (JetRing n) := by
  classical
  exact (tests_finite (Fin n) k).toFinset.filter (fun p => p ∈ M.chartIdeal j (Y : Set X))

theorem mem_chartRelations {Y : Subvariety X} {k : ℕ} {p : JetRing n} :
    p ∈ M.chartRelations Y j k ↔ p ∈ tests (Fin n) k ∧ p ∈ M.chartIdeal j (Y : Set X) := by
  classical
  simp only [chartRelations,Finset.mem_filter,Set.Finite.mem_toFinset]

theorem component_chartRelations {Y : Subvariety X} {k : ℕ}
    (hY : Y ∈ M.chartBounded k) {x : X} (hx : x ∈ (Y : Set X)) (hj : M.rep x j ≠ 0) :
    Y ∈ maximalMembers (inside (M.chartCut j (M.chartRelations Y j ((k+1)^2)))) := by
  obtain ⟨i,E,⟨v,hv,hi⟩,hE,h⟩ := hY
  refine ⟨fun y hy hyj p hp => (M.mem_chartIdeal _ _ _).mp (M.mem_chartRelations.mp hp).2 y hy hyj,
    fun W hW hlt => h.2 W ?_ hlt⟩
  intro y hy hyi p hp
  obtain ⟨q,hq,d,_,hd,he⟩ := exists_homogeneous_test i (hE p hp)
  have hq' : q ∈ M.chartIdeal i (Y : Set X) := by
    apply (M.mem_chartIdeal _ _ _).mpr
    intro z hz hzi
    rw [he (M.chart i z) (div_self hzi)]
    exact h.1 hz hzi _ hp
  have hmem := M.mem_chartRelations.mpr ⟨hq,M.chartIdeal_homogeneous (j := j) hd hv hi hq'⟩
  have hW' : q ∈ M.chartIdeal j (W : Set X) :=
    (M.mem_chartIdeal _ _ _).mpr (fun z hz hzj => hW hz hzj _ hmem)
  rw [← he (M.chart i y) (div_self hyi)]
  exact (M.mem_chartIdeal _ _ _).mp (M.chartIdeal_homogeneous hd (hlt.le hx) hj hW') y hy hyi

variable {M} {k : ℕ → ℕ} {x : ℕ → X} {g : ℝ}

theorem BaseLocus.eq_of_chartBounded (B : BaseLocus (M := M) L u j Z x)
    (h : M.BaseSamples L u g j Z x) (hu : Tendsto u (L : Filter ℕ) atTop)
    (hk : Subpower L k u) (hZ : ∀ᶠ a in (L : Filter ℕ), Z a ∈ M.chartBounded (k a)) :
    ∀ᶠ a in (L : Filter ℕ), B.Y a = Z a := by
  let E := fun a => M.chartRelations (Z a) j ((k a + 1)^2)
  have he : LowHeightList L u E := lowHeightList_of_tests hu ((hk.add hu (subpower_const hu 1)).pow 2)
    (.of_forall fun a p hp => (M.mem_chartRelations.mp hp).1)
  have hv : ∀ᶠ a in (L : Filter ℕ), ∀ q ∈ E a, ∀ y ∈ (B.Y a : Set X), M.rep y j ≠ 0 →
      eval (M.chart j y) q = 0 := by
    apply he.eventually_all
    intro q hq hq'
    apply B.vanishes h hu hq
    filter_upwards [h.mem] with a ha
    rcases hq' a with ht | ht
    · exact (M.mem_chartIdeal _ _ _).mp (M.mem_chartRelations.mp ht).2 _ ha.1 ha.2
    rw [ht,map_zero]
  filter_upwards [h.mem,hZ,hv,B.contains] with a ha hz hv hl
  by_contra hn
  exact (M.component_chartRelations hz ha.1 ha.2).2 (B.Y a) (fun y hy hyj q hq => hv q hq y hy hyj)
    (lt_of_le_of_ne hl (Ne.symm hn))

end
end ZilberPink.Coordinates.ProjectiveModel
