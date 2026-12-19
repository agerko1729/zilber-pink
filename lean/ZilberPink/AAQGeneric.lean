import ZilberPink.ZLBase

/-!
# One point avoiding the nonzero tests in a finite list

Here avoidance is exact. No lower bound for the nonzero
values at this point is needed.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Filter Set MvPolynomial Precision Separation
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] {n : ℕ} (M : ProjectiveModel X n)
    {L : Ultrafilter ℕ} {u : ℕ → ℕ} {Z : ℕ → Subvariety X} {j : Fin n}

theorem exists_avoiding_tests (Y : Subvariety X) (hj : ∃ y ∈ (Y : Set X), M.rep y j ≠ 0) (k : ℕ) :
    ∃ y ∈ (Y : Set X), M.rep y j ≠ 0 ∧
      ∀ p ∈ tests (Fin n) k, eval (M.chart j y) p = 0 → p ∈ M.chartIdeal j (Y : Set X) := by
  classical
  let I := M.chartIdeal j (Y : Set X)
  let A := (tests_finite (Fin n) k).toFinset.filter (fun p => p ∉ I)
  have hn : (∏ p ∈ A, p) ∉ I := by
    intro h
    obtain ⟨p,hp,hm⟩ := (M.isPrime_chartIdeal j Y hj).prod_mem_iff.mp h
    exact (Finset.mem_filter.mp hp).2 hm
  rw [show I = M.chartIdeal j (Y : Set X) from rfl, M.mem_chartIdeal] at hn
  push Not at hn
  obtain ⟨y,hy,hyj,h⟩ := hn
  refine ⟨y,hy,hyj,fun p hp he => ?_⟩
  by_contra ht
  apply h
  rw [map_prod]
  exact Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨(tests_finite _ _).mem_toFinset.mpr hp,ht⟩) he

structure AvoidsTests (L : Ultrafilter ℕ) (u : ℕ → ℕ) (j : Fin n)
    (Z : ℕ → Subvariety X) (x : ℕ → X) : Prop where
  mem : ∀ᶠ a in (L : Filter ℕ), x a ∈ (Z a : Set X) ∧ M.rep (x a) j ≠ 0
  test : ∀ᶠ a in (L : Filter ℕ), ∀ p ∈ tests (Fin n) (u a),
    eval (M.chart j (x a)) p = 0 → p ∈ M.chartIdeal j (Z a : Set X)

theorem exists_avoidsTests (h : ∀ᶠ a in (L : Filter ℕ), ∃ y ∈ (Z a : Set X), M.rep y j ≠ 0) :
    ∃ x, M.AvoidsTests L u j Z x := by
  classical
  have he (a : ℕ) : ∃ x, (∃ y ∈ (Z a : Set X), M.rep y j ≠ 0) →
      (x ∈ (Z a : Set X) ∧ M.rep x j ≠ 0) ∧ ∀ p ∈ tests (Fin n) (u a),
        eval (M.chart j x) p = 0 → p ∈ M.chartIdeal j (Z a : Set X) := by
    by_cases hh : ∃ y ∈ (Z a : Set X), M.rep y j ≠ 0
    · obtain ⟨y,hy,hj,hp⟩ := M.exists_avoiding_tests (Z a) hh (u a)
      exact ⟨y,fun _ => ⟨⟨hy,hj⟩,hp⟩⟩
    exact ⟨(Z a).isIrreducible.1.choose,fun hy => (hh hy).elim⟩
  choose x hx using he
  exact ⟨x,h.mono fun a ha => (hx a ha).1,h.mono fun a ha => (hx a ha).2⟩

end
end ZilberPink.Coordinates.ProjectiveModel
