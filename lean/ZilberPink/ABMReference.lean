import ZilberPink.AARReference
import ZilberPink.SampleOrbitRank
import ZilberPink.RealDomainAction

/-!
# Generic orbit representatives near arbitrary points

The sample need not be a smooth point of the subvariety.
A sheet of maximal group dimension accumulates there. On
that sheet the nearby flags lie in a single real orbit.
-/

namespace ZilberPink.Coordinates.Variation

open Filter Set
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
    {n r : ℕ} {M : ProjectiveModel X n} (V : Variation M r) (hs : M.Smooth)
    {Z : Subvariety X} {i x : X}

include hs

theorem exists_orbit_reference (hx : x ∈ (Z : Set X)) (hi : x ∈ V.patch i)
    {N : X → Prop} (hN : M.Near x N) :
    ∃ v ∈ (Z : Set X), ∃ hv : v ∈ V.patch i, N v ∧ V.dimPointLie v = V.data.g Z ∧
      V.markedGroup i x ⊆ V.markedGroup i v ∧
      Filtered.rank (parabolicSpace V.label (V.H i v)) (V.chartLieSpace hv) = V.data.a Z ∧
      V.H i x ∈ orbitFrames V.label (realIdentityGroup (V.markedGroup i v)) (V.H i v) := by
  obtain ⟨E,hE,hn,hreg⟩ := M.generic_immersedPlot Z
  obtain ⟨y,_,hy,hd,_,_,hle,_,hcl⟩ := V.regular_control_max hs hx hi hE hn hreg
  have hG := V.markedGroup_rational hy
  let P := fun z => N z ∧ (V.markedGroup i z ⊆ V.markedGroup i y →
    V.H i z ∈ orbitFrames V.label (realIdentityGroup (V.markedGroup i y)) (V.H i x))
  have hr : M.Near x P := hN.and (V.near_real_orbit_of_subset hs hi hG hle)
  obtain ⟨u,hu,hpu⟩ := ((mem_closure_iff_frequently.mp hcl).and_eventually
    ((M.eventually_point_iff x (fun u => M.Near (M.value u) P)).mpr hr.near)).exists
  obtain ⟨v,hv,⟨⟨hNv,ho⟩,hm⟩,hvm,hvr⟩ := V.exists_maxima_near hs hu.1 (hpu.and hu.2.2)
  obtain ⟨hiv,hsub⟩ := hm hv
  have he : V.chartLieSpace hiv = V.chartLieSpace hy :=
    Submodule.eq_of_le_of_finrank_eq (lieSpace_mono _ _ hsub)
      ((V.chart_finrank hiv).symm.trans (hvm.trans (hd.symm.trans (V.chart_finrank hy))))
  have heq : V.markedGroup i y = V.markedGroup i v :=
    Subset.antisymm ((V.markedGroup_rational hiv).pointGroup_subset_of_lie (V.polarized i y hy).basis he.ge) hsub
  refine ⟨v,hv,hiv,hNv,hvm,hle.trans heq.le,(V.chart_orbitRank hiv).symm.trans hvr,?_⟩
  rw [← heq]
  exact hG.mem_real_orbit_symm (V.polarized i x hi).basis (ho hsub)

end
end ZilberPink.Coordinates.Variation
