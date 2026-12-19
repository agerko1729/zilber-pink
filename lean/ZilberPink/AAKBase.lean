import ZilberPink.AAKValue
import ZilberPink.AAKScale

/-!
# Base separation from a finite arithmetic avoidance problem

An algebraic point of polynomial cost need only avoid the
nonidentically vanishing base tests of the finite list.
There is no arithmetic condition on its period values.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Filter Sampling Precision MvPolynomial

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}
    {L : Ultrafilter ℕ} {u : ℕ → ℕ} {Z : ℕ → Subvariety X} {b : ℕ → X} {j : Fin n}

theorem baseSamples_of_algebraic (N : ℕ) :
    ∃ c : ℕ, ∀ (L : Ultrafilter ℕ) (u : ℕ → ℕ) (Z : ℕ → Subvariety X) (b : ℕ → X) (j : Fin n),
      Tendsto u (L : Filter ℕ) atTop → (∀ᶠ a in (L : Filter ℕ), b a ∈ (Z a : Set X) ∧ M.rep (b a) j ≠ 0) →
      (∀ᶠ a in (L : Filter ℕ), AlgebraicBudget (M.chart j (b a)) (u a ^ N)) →
      (∀ᶠ a in (L : Filter ℕ), ∀ p ∈ tests (Fin n) (u a), eval (M.chart j (b a)) p = 0 →
        p ∈ M.chartIdeal j (Z a : Set X)) → M.BaseSamples L u c j Z b := by
  obtain ⟨c,hc⟩ := algebraic_value_lower n N
  refine ⟨c,fun L u Z b j hu hz hb ha => ⟨hz,fun p hp he => ?_⟩⟩
  obtain ⟨r,hr,hv⟩ := he
  filter_upwards [hu.eventually hc,hu.eventually (eventually_gt_atTop 1),hb,ha,hv,hp.eventually_tests]
    with a hc hu hb ha hv hp
  apply (M.mem_chartIdeal _ _ _).mp
  apply ha _ hp
  by_contra hn
  have hlow := hc _ hb _ hp hn
  have hh : Real.exp (-((u a : ℝ)^r)) < Real.exp (-((u a : ℝ)^c)) := by
    rw [Real.exp_lt_exp,neg_lt_neg_iff,← Real.rpow_natCast]
    exact Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast hu) hr
  exact hh.not_ge (hlow.trans hv)

end ZilberPink.Coordinates.ProjectiveModel
