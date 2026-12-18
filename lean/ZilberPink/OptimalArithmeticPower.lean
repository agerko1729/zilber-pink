import ZilberPink.OptimalGraphEstimates

/-!
# Family bounds using estimates on optima of the high power

Use the same coordinates, family laws and component bounds as
for `ArithmeticPower`. The presentation estimate below can also
be passed to `fromCover` to construct an `AmbientReduction`.
-/

namespace ZilberPink.Coordinates

open Set

variable {X P : Type} [TopologicalSpace X] [IrreducibleSpace X]
  {n r : ℕ} {M : ProjectiveModel X n} {V : Variation M r}
  {h : M.StableOverAlgebraics} {A : Set X} {B H : Subvariety X → ℕ}

namespace PowerCoordinates

variable (c : PowerCoordinates P X A) (e : V.OptimalGraphEstimates h A B H) (hs : M.Smooth)
  {U : Set (Set P)} {a d : Set P → ℤ}
  (hU : c.pull '' inside A = U)
  (ha : ∀ Z ∈ inside A, a (c.pull Z) = V.data.a Z)
  (hd : ∀ Z ∈ inside A, d (c.pull Z) = sdim Z)

include e hs hU ha hd

theorem finite_defined_of_optimal_graphs : (optima (fun Y => a Y - d Y) U).Finite ∧
    ∀ Z ∈ optima (fun Y => a Y - d Y) U, Chow.DefinedOverAlgebraics (c.presentation M) Z := by
  obtain ⟨hf, hdef⟩ := e.finite_defined hs
  have he : optima ((fun Y => a Y - d Y) ∘ c.pull) (inside A) =
      optima V.data.e (inside A) := by
    apply optima_shift 0
    intro Z hz
    simp only [Function.comp_apply, ha Z hz, hd Z hz, add_zero]
    rfl
  have hu := optima_subset_image c.pull (fun Y => a Y - d Y) hU
    (fun _ _ _ hy hl => c.strict hy hl)
  rw [he] at hu
  refine ⟨(hf.image _).subset hu, ?_⟩
  intro Y hy
  obtain ⟨Z, hz, rfl⟩ := hu hy
  exact c.defined_pull (hdef Z hz)

/-- For the presentation in `fromCover`, use the incidence height
cost and any auxiliary cost. Finiteness on the power has already
been established with the original costs. -/
theorem estimates_of_optimal_graphs (K : Set P → ℕ) :
    Chow.Estimates (c.presentation M) a d U (Chow.heightCost (c.presentation M)) K := by
  have hn : 0 < (c.presentation M).n := M.coordinates_pos (Classical.arbitrary X)
  have hu : ∀ Y ∈ U, 0 ≤ a Y ∧ 0 ≤ d Y ∧ Y ⊆ (c.presentation M).ambient := by
    rw [← hU]
    rintro _ ⟨Z, hz, rfl⟩
    rw [ha Z hz, hd Z hz]
    exact ⟨Int.natCast_nonneg _, Int.natCast_nonneg _, inter_subset_left⟩
  exact (Chow.height_estimates_iff _ K hn (fun Y hy => (hu Y hy).1)
    (fun Y hy => (hu Y hy).2.1) (fun Y hy => (hu Y hy).2.2)).mpr
      (c.finite_defined_of_optimal_graphs e hs hU ha hd)

end PowerCoordinates

/-- Uniformity in the fiber parameter needs the two graph comparisons
and the cost bounds only on optima of the arithmetic input. -/
theorem uniform_optima_of_optimal_graphs {D E : Type} {G : FiberPower.Family D E}
    (laws : FiberPower.Laws G)
    (comp : ∀ j ≤ G.t, ∀ Y ∈ G.power (j + 1), ∃ m : ℕ, ∀ u,
      (G.components Y u).Finite ∧ (G.components Y u).ncard ≤ m)
    (c : PowerCoordinates (FiberPower.Points D E) X A)
    (hU : c.pull '' inside A = G.power (G.t + 1))
    (ha : ∀ Z ∈ inside A, G.a (c.pull Z) = V.data.a Z)
    (hd : ∀ Z ∈ inside A, G.dim (c.pull Z) = sdim Z)
    (e : V.OptimalGraphEstimates h A B H) (hs : M.Smooth) :
    ∃ m : ℕ, ∀ b : D, (optima G.fiberDefect (G.fiber b)).Finite ∧
      (optima G.fiberDefect (G.fiber b)).ncard ≤ m :=
  FiberPower.uniform_fiber_optima laws (c.finite_defined_of_optimal_graphs e hs hU ha hd).1 comp

end ZilberPink.Coordinates
