import ZilberPink.ABYSections
import ZilberPink.ABYLocal

/-!
# A uniform relative dimension bound on a Zariski open

One exceptional closed set works for every irreducible
subvariety of the source. Neither the map nor its
restriction needs to be proper.
-/

namespace ZilberPink.Coordinates.ProjectiveModel.RegularInCharts

open Set

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T] {n m : ℕ}
    {M : ProjectiveModel X n} {N : ProjectiveModel T m} {f : X → T}
    (hf : M.RegularInCharts N f) (Y : Subvariety X)

private theorem avoid_union (W : Subvariety X) {A B : Set X} (hA : IsClosed A) (hB : IsClosed B)
    (ha : ¬ (W : Set X) ⊆ A) (hb : ¬ (W : Set X) ⊆ B) : ¬ (W : Set X) ⊆ A ∪ B := fun h =>
  (isPreirreducible_iff_isClosed_union_isClosed.mp W.isIrreducible.2 A B hA hB h).elim ha hb

theorem generic_relative_dim :
    ∃ E : Set X, IsClosed E ∧ ¬ (Y : Set X) ⊆ E ∧ ∀ Z : Subvariety X, Z ≤ Y → ¬ (Z : Set X) ⊆ E →
      sdim Z - sdim (hf.imageClosure Z) ≤ sdim Y - sdim (hf.imageClosure Y) := by
  obtain ⟨D,hD,hd,hL⟩ := hf.generic_plot_lifts Y
  obtain ⟨S,hS,hs,hY⟩ := M.generic_immersedPlot_on Y
  obtain ⟨R,hR,hr,hI⟩ := N.generic_immersedPlot_on (hf.imageClosure Y)
  have hR' := hR.preimage hf.continuous
  have hr' : ¬ (Y : Set X) ⊆ f ⁻¹' R :=
    fun h => hr (closure_minimal (image_subset_iff.mpr h) hR)
  let E := D ∪ S ∪ f ⁻¹' R
  have hE : IsClosed E := (hD.union hS).union hR'
  refine ⟨E,hE,avoid_union Y (hD.union hS) hR' (avoid_union Y hD hS hd hs) hr',fun Z hZY hz => ?_⟩
  obtain ⟨W,hW,hw,hZ⟩ := M.generic_immersedPlot_on Z
  obtain ⟨x,hx,he⟩ := not_subset.mp (avoid_union Z hE hW hz hw)
  have hx' := hZY hx
  obtain ⟨A⟩ := hY x hx' (fun h => he (.inl (.inl (.inr h))))
  obtain ⟨B⟩ := hZ x hx (fun h => he (.inr h))
  obtain ⟨C⟩ := hI (f x) (subset_closure ⟨x,hx',rfl⟩) (fun h => he (.inl (.inr h)))
  obtain ⟨v,hv,hp,hy,he⟩ := hL x hx' (fun h => he (.inl (.inl (.inl h)))) _ _ C.center C.plot C.lands
  exact hf.relative_dim_le_at hZY A B C hv hp hy he

end ZilberPink.Coordinates.ProjectiveModel.RegularInCharts
