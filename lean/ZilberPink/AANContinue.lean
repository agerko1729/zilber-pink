import ZilberPink.AANAnalytic

/-!
# Agreement on one germ suffices for a flat isomorphism
-/

namespace ZilberPink.Coordinates

open Arithmetic Filter Set
open scoped Topology

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}

theorem ProjectiveModel.univ_of_plot_zeros (hs : M.Smooth) {S : Set M.Points}
    (ha : ∀ {d : ℕ} {g : Vec d → X}, M.Plot g → ComplexGerms.ZerosAt ((M.point ∘ g) ⁻¹' S) 0)
    (hn : (interior S).Nonempty) : S = univ := by
  letI := M.pathConnected_points
  have hcl : IsClosed (interior S) := by
    apply isClosed_of_closure_subset
    intro x hx
    obtain ⟨P⟩ := hs.2.exists_local_plot (M.value x)
    let g := M.point ∘ P.g
    have ho : 𝓝 x ≤ map g (𝓝 0) := by
      intro U hU
      exact (M.eventually_point_iff (M.value x) (· ∈ U)).mpr (P.near_of_eventually hU)
    have hc : ∀ᶠ t in 𝓝 0, ContinuousAt g t := by
      filter_upwards [P.plot.eventually_plot] with t ht
      simpa only [g,Function.comp_def,add_sub_cancel] using
        ht.continuousAt_point.comp_of_eq (continuousAt_id.sub (continuousAt_const (y := t))) (sub_self t)
    have hh : ∃ᶠ t in 𝓝 0, g t ∈ interior S := (mem_closure_iff_frequently.mp hx).filter_mono ho
    have hm : 0 ∈ closure (interior (g ⁻¹' S)) :=
      mem_closure_iff_frequently.mpr ((hh.and_eventually hc).mono fun t ht =>
        mem_interior_iff_mem_nhds.mpr (ht.2 (mem_interior_iff_mem_nhds.mp ht.1)))
    exact mem_interior_iff_mem_nhds.mpr
      (ho (mem_interior_iff_mem_nhds.mp ((ha P.plot).mem_interior_of_closure_interior hm)))
  have he := (isClopen_iff.mp ⟨hcl,isOpen_interior⟩).resolve_left hn.ne_empty
  exact eq_univ_of_forall fun x => interior_subset (he.symm ▸ mem_univ x)

end ZilberPink.Coordinates
