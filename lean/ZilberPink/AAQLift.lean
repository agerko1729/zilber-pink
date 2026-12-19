import ZilberPink.AAQRecovered
import ZilberPink.AAQChart

/-!
# Simultaneous bounds after an affine lift

Each sequence of tests may have a different coefficient
field at each index. The exponent must be independent
of the sequence of tests.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Filter Set MvPolynomial Precision Separation
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] {n : ℕ} (M : ProjectiveModel X n)
    {L : Ultrafilter ℕ} {u : ℕ → ℕ} {Z : ℕ → Subvariety X} {j : Fin n}

variable [IrreducibleSpace X]

theorem separated_of_lift (hu : Tendsto u (L : Filter ℕ) atTop) (hM : M.StableOverAlgebraics)
    {k : ℕ → ℕ} (hk : Subpower L k u) {E : ℕ → Finset (JetRing n)} (hE : LowHeightList L u E)
    (hm : ∀ᶠ a in (L : Filter ℕ), Z a ∈ maximalMembers (inside (M.chartCut j (E a))))
    {x : ℕ → X} (h : M.AvoidsTests L u j Z x) (N : Locus.MaximalSystem L u (M.chart j ∘ x))
    {y : ℕ → Vec n} {C : ℕ} (hy : ∀ᶠ a in (L : Filter ℕ), y a ∈ PrimeChart.locus (N.prime a))
    (hb : ∀ q : ℕ → JetRing n, LowHeight L u q → ∀ᶠ a in (L : Filter ℕ),
      ‖eval (y a) (q a)‖ ≤ Real.exp ((u a : ℝ)^C) ∧
        (eval (M.chart j (x a)) (q a) ≠ 0 → Real.exp (-((u a : ℝ)^C)) ≤ ‖eval (y a) (q a)‖)) :
    ∀ᶠ a in (L : Filter ℕ), ∃ z, M.SeparatedTests (Z a) (k a) (((k a : ℝ)+1)*(u a : ℝ)^C) z := by
  classical
  have hr := h.recover N hu hM hE hm hy (fun p hp =>
    (hb (fun _ => p) (lowHeight_const hu hp)).mono fun _ hh hn =>
      norm_pos_iff.mp ((Real.exp_pos _).trans_le (hh.2 hn)))
  let K := fun a => (k a + 1)^2
  let T := fun a => (tests_finite (Fin n) (K a)).toFinset
  have hK : Subpower L K u := (Subpower.add hu hk (subpower_const hu 1)).pow 2
  have hT : LowHeightList L u T :=
    lowHeightList_of_tests hu hK (.of_forall fun a _ ht => (tests_finite _ _).mem_toFinset.mp ht)
  have hl : ∀ᶠ a in (L : Filter ℕ), ∀ p ∈ T a,
      p ∉ M.chartIdeal j (Z a : Set X) → Real.exp (-((u a : ℝ)^C)) ≤ ‖eval (y a) p‖ := by
    apply hT.eventually_all
    intro q hq _
    filter_upwards [h.test,hq.eventually_tests,hb q hq] with a hx hq' he hn
    exact he.2 (fun hz => hn (hx _ hq' hz))
  have hh (i : Fin n) : ∀ᶠ a in (L : Filter ℕ), ‖y a i‖ ≤ Real.exp ((u a : ℝ)^C) := by
    filter_upwards [hb _ (lowHeight_X hu i)] with a ha
    simpa only [eval_X] using ha.1
  filter_upwards [hr,hl,eventually_all.mpr hh] with a hz he hh
  obtain ⟨z,hz,hj,hc⟩ := hz
  refine ⟨z,M.separatedTests_of_chart hz hj (by positivity) ?_ ?_⟩
  · rwa [hc]
  rw [hc]
  exact fun p hp => he p ((tests_finite _ _).mem_toFinset.mpr hp)

end
end ZilberPink.Coordinates.ProjectiveModel
