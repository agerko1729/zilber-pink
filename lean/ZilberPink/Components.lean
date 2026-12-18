import ZilberPink.ProjectiveTopology
import ZilberPink.Reduction

/-!
# Reduction of closed inputs to irreducible closed subsets

In a finite closed union every irreducible subset lies in one member.
An optimum inside the union remains optimal inside that member since
every strict enlargement there is also eligible in the union. No
monotonicity of the defect is required.
-/

namespace ZilberPink

open Set TopologicalSpace

section

variable {X : Type*} [TopologicalSpace X] (d : Subvariety X → ℤ)

theorem optima_inside_sUnion_subset {S : Set (Set X)} (hs : S.Finite)
    (hc : ∀ A ∈ S, IsClosed A) :
    optima d (inside (⋃₀ S)) ⊆ ⋃ A ∈ S, optima d (inside A) := by
  classical
  rintro Z ⟨hz, hd⟩
  have hu : (Z : Set X) ⊆ ⋃₀ (hs.toFinset : Set (Set X)) := by
    rw [hs.coe_toFinset]
    exact hz
  obtain ⟨A, ha, hza⟩ := isIrreducible_iff_sUnion_isClosed.mp Z.isIrreducible hs.toFinset
    (fun A hA => hc A (hs.mem_toFinset.mp hA)) hu
  have hA := hs.mem_toFinset.mp ha
  refine mem_iUnion₂.mpr ⟨A, hA, hza, fun Y hy hlt => ?_⟩
  exact hd Y (fun _ hx => ⟨A, hA, hy hx⟩) hlt

/-- It suffices to control optima on irreducible closed inputs. -/
theorem finite_optima_inside_of_components [NoetherianSpace X]
    (h : ∀ Y : Subvariety X, (optima d (inside (Y : Set X))).Finite)
    (A : Set X) (hc : IsClosed A) : (optima d (inside A)).Finite := by
  obtain ⟨S, hs, hcl, hir, rfl⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hc
  have hu : (⋃ B ∈ S, optima d (inside B)).Finite :=
    hs.biUnion (fun B hb => h ⟨B, hir B hb, hcl B hb⟩)
  exact hu.subset (optima_inside_sUnion_subset d hs hcl)

end

namespace Coordinates

/-- The arithmetic realization is needed only for irreducible closed
inputs, including the whole base. -/
theorem conclusion_of_component_reductions {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
    {n r : ℕ} {M : ProjectiveModel X n} (V : Variation M r) (hs : M.Smooth) (hg : Geometry V)
    (h : ∀ Y : Subvariety X, Nonempty (AmbientReduction V.data.e (inside (Y : Set X))))
    (A : Set X) (hc : IsClosed A) : LocusConclusion V.data A := by
  letI := M.noetherian
  have hf (Y : Subvariety X) : (optima V.data.e (inside (Y : Set X))).Finite := by
    obtain ⟨R⟩ := h Y
    exact R.finite
  have hu : inside ((whole X) : Set X) = Set.univ := eq_univ_of_forall le_whole
  exact conclusion_of_two_inputs V hs hg A (hu ▸ hf (whole X))
    (finite_optima_inside_of_components V.data.e hf A hc)

end Coordinates
end ZilberPink
