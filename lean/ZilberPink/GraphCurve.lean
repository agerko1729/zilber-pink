import ZilberPink.GraphSpread

/-!
# Exact strength of the graph hypotheses for a curve input

All input components have dimension at most one. Existence of
costs satisfying the graph hypotheses is equivalent to finiteness
and arithmetic descent of the optima. The converse uses no graph.
The ambient base may have higher dimension.
-/

namespace ZilberPink.Coordinates.Variation

open Set

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
    {n r : ℕ} {M : ProjectiveModel X n} (V : Variation M r) {A : Set X}

theorem componentTest_iff_optimal_of_curve
    (hd : ∀ C ∈ maximalMembers (inside A), sdim C ≤ 1) {Z : Subvariety X} (hz : Z ∈ inside A) :
    V.PassesComponentTest A Z ↔ Z ∈ optima V.data.e (inside A) := by
  have inc := sdim_strictMono (M.height_lt_top (whole X))
  refine ⟨fun ht => ⟨hz, ?_⟩, V.componentTest_of_optimum (M.height_lt_top (whole X))⟩
  intro Y hY hlt
  obtain ⟨C, hC, hc⟩ := exists_maximal_above sdim (inside A) (sdim (whole X))
    (fun U _ => inc.monotone (le_whole U)) (fun _ _ _ _ hp => inc hp) hY
  have h₀ : 0 ≤ sdim Z := Int.natCast_nonneg _
  have h₁ := inc hlt
  have h₂ := hd C hC
  rcases hc.eq_or_lt with rfl | hstrict
  · have ha := ht Y hC hlt
    change V.data.a Z - sdim Z < V.data.a Y - sdim Y
    omega
  · have h₃ := inc hstrict
    omega

/-- A test of logical strength. In the converse the set passing
the component test is already finite and arithmetic. -/
theorem graphEstimates_iff_of_curve (hs : M.Smooth) (hM : M.StableOverAlgebraics)
    (hA : Chow.DefinedOverAlgebraics M.chow A)
    (hd : ∀ C ∈ maximalMembers (inside A), sdim C ≤ 1) :
    (∃ B H, V.GraphEstimates hM A B H) ↔
      (optima V.data.e (inside A)).Finite ∧
        ∀ Z ∈ optima V.data.e (inside A), Chow.DefinedOverAlgebraics M.chow (Z : Set X) := by
  constructor
  · rintro ⟨_, _, e⟩
    exact e.finite_defined hs
  · rintro ⟨hf, ha⟩
    exact ⟨_, _, V.graphEstimates_of_finite_candidates hM hA hf ha
      (fun _ hz ht => (V.componentTest_iff_optimal_of_curve hd hz).mp ht) (fun _ => 2)⟩

end ZilberPink.Coordinates.Variation
