import ZilberPink.ArithmeticPower
import ZilberPink.PrecisionComparison

/-!
# Finiteness from ordinary and finite-precision graph data

In this sufficient condition the geometric and size inputs
concern subvarieties without any optimality test. Optimality
forces large orbit drops, so we restrict the comparisons accordingly. As in
§8.2, one scale bounds both the initial arithmetic cost and
the cost of the auxiliary basis.
-/

namespace ZilberPink.Coordinates.Variation

open Filter

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
  {M : ProjectiveModel X n} (V : Variation M r)

/-- Conditions on an arithmetic input. The ordinary comparison
is needed only when the arithmetic envelope is larger and its
orbit dimension rises by at least two. The second comparison
is requested on every growing arithmetic sequence satisfying
the test against the input components. Both costs are fixed in advance. -/
structure GraphEstimates (h : M.StableOverAlgebraics) (A : Set X)
    (B H : Subvariety X → ℕ) : Prop where
  defined : Chow.DefinedOverAlgebraics M.chow A
  height : ∃ f : ℕ → ℕ, Monotone f ∧ ∀ Z ∈ inside A,
    Chow.DefinedOverAlgebraics M.chow (Z : Set X) →
      (Z : Set X) ∈ Chow.heightBounded M.chow (f (B Z))
  ordinary : ∀ Z ∈ inside A, ¬ Chow.DefinedOverAlgebraics M.chow (Z : Set X) →
    V.data.a Z + 2 ≤ V.data.a (h.envelope Z) →
    ∃ q : V.MarkedGraph (h.envelope Z), q.OrdinaryInput Z
  precision : ∀ Z : ℕ → Subvariety X,
    (∀ i, Z i ∈ inside A ∧ Chow.DefinedOverAlgebraics M.chow (Z i : Set X)) →
    (∀ i, V.PassesComponentTest A (Z i)) → (∀ i, i + 2 ≤ B (Z i)) →
    ∃ (L : Ultrafilter ℕ) (g : ℝ) (Y : ℕ → Subvariety X),
      let u := fun i => max (B (Z i)) (H (Z i))
      (L : Filter ℕ) ≤ atTop ∧ 0 ≤ g ∧
      (∀ᶠ i in (L : Filter ℕ), Y i ∈ inside A ∧ Z i ≤ Y i ∧
        Chow.DefinedOverAlgebraics M.chow (Y i : Set X)) ∧
      Nonempty (V.PrecisionInput L u g Z Y) ∧
      Subpower L (B ∘ Y) u ∧ (Subpower L (B ∘ Z) u → Subpower L (H ∘ Z) u)

/-- On a single algebraic point both costs can be constant for
any variation. Neither graph comparison is needed on this input. -/
theorem graphEstimates_singleton (h : M.StableOverAlgebraics) {x : X}
    (hx : M.AlgebraicPoint x) : V.GraphEstimates h {x} (fun _ => 2) (fun _ => 2) := by
  letI := M.t1
  have hd : Chow.DefinedOverAlgebraics M.chow {x} := by
    rw [← (isClosed_singleton (x := x)).closure_eq]
    exact h.closure_defined_of_algebraicPoint (by simpa using hx)
  obtain ⟨b, hb⟩ := (Chow.exists_heightBounded_iff M.chow).mpr
    (Chow.described_of_definedOverAlgebraics (M.coordinates_pos x) hd)
  have he (Z : Subvariety X) (hz : Z ∈ inside {x}) : (Z : Set X) = {x} := by
    obtain ⟨y, hy⟩ := Z.isIrreducible.1
    have hyx : y = x := hz hy
    exact Set.Subset.antisymm hz (Set.singleton_subset_iff.mpr (hyx ▸ hy))
  refine ⟨hd, ⟨fun _ => b, monotone_const, ?_⟩, ?_, ?_⟩
  · intro Z hz _
    rwa [he Z hz]
  · intro Z hz hn
    exact (hn ((he Z hz).symm ▸ hd)).elim
  · intro Z _ _ hc
    have := hc 1
    change 1 + 2 ≤ 2 at this
    omega

/-- Every stable model admits a nonempty input with graph estimates. -/
theorem exists_graphEstimates_singleton (h : M.StableOverAlgebraics) :
    ∃ x, M.AlgebraicPoint x ∧ V.GraphEstimates h {x} (fun _ => 2) (fun _ => 2) := by
  obtain ⟨x, hx⟩ := (h.envelope (whole X)).isIrreducible.1
  obtain ⟨j, hj⟩ : ∃ j, M.rep x j ≠ 0 := by
    by_contra! he
    exact M.nonzero x (funext he)
  obtain ⟨y, _, _, _, hy⟩ := h.exists_algebraicPoint_in_chart (h.envelope_defined (whole X))
    hx hj univ_mem
  exact ⟨y, hy, V.graphEstimates_singleton h hy⟩

namespace GraphEstimates

variable {V} {h : M.StableOverAlgebraics} {A : Set X} {B H : Subvariety X → ℕ}
  (e : V.GraphEstimates h A B H) (hs : M.Smooth)

include e hs

theorem arithmetic : V.ArithmeticEstimates h A B H := by
  refine ⟨e.defined, e.height, ?_, ?_⟩
  · intro Z hz hn hd
    obtain ⟨q, hq⟩ := e.ordinary Z hz hn hd
    exact q.ordinary hs.2 h hq
  · intro Z hz hb
    obtain ⟨L, g, Y, hl, hg, hy, ⟨q⟩, hc, hH⟩ :=
      e.precision Z (fun i => ⟨(hz i).1.1, (hz i).2⟩)
        (fun i => V.componentTest_of_optimum hs.1 (hz i).1) hb
    have hu : Tendsto (fun i => max (B (Z i)) (H (Z i))) (L : Filter ℕ) atTop := by
      apply tendsto_atTop.mpr
      intro t
      filter_upwards [(eventually_ge_atTop t).filter_mono hl] with i hi
      exact (hi.trans ((Nat.le_add_right i 2).trans (hb i))).trans (le_max_left _ _)
    refine ⟨L, inferInstance, hl, Y, ?_, hc, hH⟩
    filter_upwards [hy, q.comparison ⟨hg, hu⟩] with i hi hq
    exact ⟨hi.1, hi.2.1, hq⟩

/-- Conditional finiteness and descent for one arithmetic input. -/
theorem finite_defined : (optima V.data.e (inside A)).Finite ∧
    ∀ Z ∈ optima V.data.e (inside A), Chow.DefinedOverAlgebraics M.chow (Z : Set X) :=
  ⟨(e.arithmetic hs).finite hs.1, fun _ hz => (e.arithmetic hs).defined_optimum hs.1 hz⟩

end GraphEstimates
end ZilberPink.Coordinates.Variation
