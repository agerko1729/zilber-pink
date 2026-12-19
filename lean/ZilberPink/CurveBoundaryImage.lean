import ZilberPink.CurveBoundaryChart
import ZilberPink.CurveBoundaryBranches

/-!
# Finitely many charts cover the image of a projected curve

Punctured neighborhoods of each parameter, including infinity,
are covered by the meromorphic branches. The central fiber
requires only finitely many further charts.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Set Filter CurveProjection.LinePatches
open scoped Topology
noncomputable section

variable {X T : Type} [TopologicalSpace X] [IrreducibleSpace X] [TopologicalSpace T]
    {n m : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel T m} {P : Finset ℂ}
    (G : N.CurveProjection P) {f : T → X} (hf : N.RegularInCharts M f) (hs : M.Smooth)

theorem exists_boundary_cover_of_finite (hs : M.Smooth) {A : Set X} (hA : A.Finite) :
    ∃ C : Finset M.BoundaryChart, ∀ y ∈ A, ∃ D ∈ C, y ∈ D.covered := by
  classical
  have h (y : X) : ∃ D : M.BoundaryChart, y ∈ D.covered := by
    obtain ⟨D,hD⟩ := (Classical.choice (interior_boundaryCoordinates hs y)).exists_chart
    exact ⟨D,hD.self_of_nhds y rfl⟩
  choose D hD using h
  exact ⟨hA.toFinset.image D,fun y hy => ⟨D y,Finset.mem_image_of_mem _ (hA.mem_toFinset.mpr hy),hD y⟩⟩

include hs hf in
private theorem CurveProjection.local_boundary_cover (x : Para) :
    ∃ C : Finset M.BoundaryChart, ∀ᶠ u in 𝓝 x, ∀ y : T,
      AffineLine.coord (G.f y) = coordinate u.1 u.2.val → ∃ D ∈ C, f y ∈ D.covered := by
  classical
  have hm : MeromorphicAt (coordinate x.1) x.2.val := by
    cases x.1
    · exact MeromorphicAt.id _
    exact (MeromorphicAt.id _).inv
  obtain ⟨I,hI,F,hF,_,he⟩ := G.exists_meromorphic_branches hm (coordinate_generic P x.1 x.2.val)
  letI := hI
  letI := Fintype.ofFinite I
  choose D hD using fun i => (hf.meromorphicCurveAt (hF i)).exists_boundaryChart hs
  obtain ⟨C,hC⟩ := exists_boundary_cover_of_finite hs ((G.finite_fiber (coordinate x.1 x.2.val)).image f)
  refine ⟨C ∪ Finset.univ.image D,?_⟩
  have hU := eventually_nhdsWithin_iff.mp (he _ (eventually_all.mpr hD))
  have hb : ∀ᶠ u in 𝓝 x, u.1 = x.1 := (continuous_fst.tendsto x).eventually (show ∀ᶠ i in 𝓝 x.1, i = x.1 by simp)
  have ht : Continuous (fun u : Para => u.2.val) := continuous_subtype_val.comp continuous_snd
  filter_upwards [hb,(ht.tendsto x).eventually hU] with u hu hU y hy
  rw [hu] at hy
  by_cases hh : u.2.val = x.2.val
  · rw [hh] at hy
    obtain ⟨E,hE,h⟩ := hC (f y) ⟨y,hy,rfl⟩
    exact ⟨E,Finset.mem_union_left _ hE,h⟩
  obtain ⟨i,z,hz,rfl⟩ := hU hh y hy
  exact ⟨D i,Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)),hz i⟩

include G hf hs in
theorem CurveProjection.exists_boundary_cover_image :
    ∃ C : Finset M.BoundaryChart, ∀ y, ∃ D ∈ C, f y ∈ D.covered := by
  classical
  choose C hC using G.local_boundary_cover hf hs
  let W := fun x : Para => {u : Para | ∀ y : T, AffineLine.coord (G.f y) = coordinate u.1 u.2.val →
    ∃ D ∈ C x, f y ∈ D.covered}
  obtain ⟨F,_,hF⟩ := isCompact_univ.elim_nhds_subcover W (fun t _ => hC t)
  refine ⟨F.biUnion C,fun y => ?_⟩
  obtain ⟨x,hx⟩ := parameter_surjective (AffineLine.coord (G.f y))
  obtain ⟨u,hu,hw⟩ := mem_iUnion₂.mp (hF (mem_univ x))
  obtain ⟨D,hD,hy⟩ := hw y hx.symm
  exact ⟨D,Finset.mem_biUnion.mpr ⟨u,hu,hD⟩,hy⟩

end
end ZilberPink.Coordinates.ProjectiveModel
