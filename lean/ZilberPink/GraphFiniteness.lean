import ZilberPink.ArithmeticPower
import ZilberPink.PrecisionComparison

/-!
# Finiteness from ordinary and finite-precision graph data

In this sufficient condition the geometric and size inputs
concern subvarieties without any optimality test. The proof
uses optimality only after the two rank comparisons. As in
§8.2, one scale bounds both the initial arithmetic cost and
the cost of the auxiliary basis.
-/

namespace ZilberPink.Coordinates.Variation

open Filter

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
  {M : ProjectiveModel X n} (V : Variation M r)

/-- Conditions on an arithmetic input. The second graph comparison
is requested on every sequence of arithmetic subvarieties whose
complexity grows at least linearly. The costs and the coordinates
are fixed before choosing that sequence. -/
structure GraphEstimates (h : M.StableOverAlgebraics) (A : Set X)
    (B H : Subvariety X → ℕ) : Prop where
  defined : Chow.DefinedOverAlgebraics M.chow A
  height : ∃ f : ℕ → ℕ, Monotone f ∧ ∀ Z ∈ inside A,
    Chow.DefinedOverAlgebraics M.chow (Z : Set X) →
      (Z : Set X) ∈ Chow.heightBounded M.chow (f (B Z))
  ordinary : ∀ Z ∈ inside A, AnalyticCover M (h.envelope Z : Set X) ∧
    ∃ q : V.MarkedGraph (h.envelope Z), q.OrdinaryInput Z
  precision : ∀ Z : ℕ → Subvariety X,
    (∀ i, Z i ∈ inside A ∧ Chow.DefinedOverAlgebraics M.chow (Z i : Set X)) →
    (∀ i, i + 2 ≤ B (Z i)) →
    ∃ (L : Ultrafilter ℕ) (g : ℝ) (Y : ℕ → Subvariety X),
      let u := fun i => max (B (Z i)) (H (Z i))
      (L : Filter ℕ) ≤ atTop ∧ 0 ≤ g ∧
      (∀ᶠ i in (L : Filter ℕ), Y i ∈ inside A ∧ Z i ≤ Y i ∧
        Chow.DefinedOverAlgebraics M.chow (Y i : Set X)) ∧
      Nonempty (V.PrecisionInput L u g Z Y) ∧
      Subpower L (B ∘ Y) u ∧ (Subpower L (B ∘ Z) u → Subpower L (H ∘ Z) u)

namespace GraphEstimates

variable {V} {h : M.StableOverAlgebraics} {A : Set X} {B H : Subvariety X → ℕ}
  (e : V.GraphEstimates h A B H) (hs : M.Smooth)

include e hs

theorem arithmetic : V.ArithmeticEstimates h A B H := by
  refine ⟨e.defined, e.height, ?_, ?_⟩
  · intro Z hz
    obtain ⟨hc, q, hq⟩ := e.ordinary Z hz
    exact q.ordinary hs.2 h hc hq
  · intro Z hz hb
    obtain ⟨L, g, Y, hl, hg, hy, ⟨q⟩, hc, hH⟩ :=
      e.precision Z (fun i => ⟨(hz i).1.1, (hz i).2⟩) hb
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
