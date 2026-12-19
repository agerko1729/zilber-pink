import ZilberPink.MTKernelLimit

/-!
# Generic orbit increments under a local strict quotient

A marked generic group controls a sheet accumulating at an
arbitrary center, even on a singular subvariety. On that sheet
one can attain the maximal group dimensions of both variations.
Lower semicontinuity for the fixed kernel compares the difference
of orbit dimensions at the center with the generic difference.
-/

namespace ZilberPink.Coordinates.Variation

open Filter Set Module
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n r s : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (W : Variation M s) {x i j : X}

def ChartProjection (i j : X) (L : Mat r →ₗ[ℂ] Mat s) (y : X) : Prop :=
  ∃ hi : y ∈ V.patch i, ∃ hj : y ∈ W.patch j,
    (V.chartLieSpace hi).map L = W.chartLieSpace hj ∧
      Filtered.Strict L (parabolicSpace V.label (V.H i y)) (parabolicSpace W.label (W.H j y))
        (V.chartLieSpace hi)

variable {V W} {L : Mat r →ₗ[ℂ] Mat s}

theorem ChartProjection.increment (h : V.ChartProjection W i j L x) (hi : x ∈ V.patch i) :
    V.pointOrbitRank x - W.pointOrbitRank x =
      Filtered.rank (parabolicSpace V.label (V.H i x)) (V.chartLieSpace hi ⊓ L.ker) := by
  obtain ⟨_, hj, he, hst⟩ := h
  rw [V.chart_orbitRank hi, W.chart_orbitRank hj, ← he, hst.rank_sub_image]

theorem ChartProjection.finrank (h : V.ChartProjection W i j L x) (hi : x ∈ V.patch i) :
    W.dimPointLie x = Module.finrank ℂ ((V.chartLieSpace hi).map L) := by
  obtain ⟨_, hj, he, _⟩ := h
  rw [he]
  exact W.chart_finrank hj

variable [IrreducibleSpace X] {Y Z : Subvariety X}

theorem exists_generic_projection (hs : M.Smooth) (hx : x ∈ (Y : Set X))
    (hnear : M.Near x (V.ChartProjection W i j L)) :
    ∃ y, ∃ hy : y ∈ V.patch i, V.markedGroup i x ⊆ V.markedGroup i y ∧
      Filtered.rank (parabolicSpace V.label (V.H i x)) (V.chartLieSpace hy) = V.data.a Y ∧
      ∀ P : X → Prop, M.Near x P → ∃ z ∈ (Y : Set X), ∃ hzi : z ∈ V.patch i,
        V.ChartProjection W i j L z ∧ P z ∧ V.chartLieSpace hzi = V.chartLieSpace hy ∧
          V.pointOrbitRank z = V.data.a Y ∧ W.pointOrbitRank z = W.data.a Y := by
  obtain ⟨hi, _⟩ := hnear.self
  obtain ⟨E, hE, hn, hreg⟩ := M.generic_immersedPlot Y
  obtain ⟨y, _, hy, hg, _, _, hle, hr, hcl⟩ := V.regular_control_max hs hx hi hE hn hreg
  let U := V.chartLieSpace hy
  refine ⟨y, hy, hle, hr, fun P hP => ?_⟩
  let Q := fun t => V.ChartProjection W i j L t ∧ P t
  have hp : M.Near x Q := hnear.and hP
  have hh := (M.eventually_point_iff x (fun u => M.Near (M.value u) Q)).mpr hp.near
  obtain ⟨u, hu, hpu⟩ := ((mem_closure_iff_frequently.mp hcl).and_eventually hh).exists
  obtain ⟨z, hz, ⟨hqz, hsub⟩, hgz, haz⟩ := V.exists_maxima_near hs hu.1 (hpu.and hu.2.2)
  obtain ⟨hzi, hzle⟩ := hsub hz
  have hzu : V.chartLieSpace hzi = U :=
    Submodule.eq_of_le_of_finrank_eq (lieSpace_mono (V.markedGroup_rational hzi) (V.markedGroup_rational hy) hzle)
      ((V.chart_finrank hzi).symm.trans (hgz.trans (hg.symm.trans (V.chart_finrank hy))))
  have hwz : W.dimPointLie z = W.data.g Y := by
    apply le_antisymm ((W.group_isGreatest Y).2 ⟨z, hz, rfl⟩)
    obtain ⟨v, hv, ⟨hqv, hvsub⟩, hgv, _⟩ := W.exists_maxima_near hs hu.1 (hpu.and hu.2.2)
    obtain ⟨hvi, hvle⟩ := hvsub hv
    change W.data.g Y ≤ W.dimPointLie z
    rw [← hgv, hqv.1.finrank hvi, hqz.1.finrank hzi, hzu]
    exact Submodule.finrank_mono (Submodule.map_mono
      (lieSpace_mono (V.markedGroup_rational hvi) (V.markedGroup_rational hy) hvle))
  exact ⟨z, hz, hzi, hqz.1, hqz.2, hzu, haz, W.orbit_of_max_group_smooth hs hz hwz⟩

theorem point_increment_le (hs : M.Smooth) (hx : x ∈ (Y : Set X))
    (hnear : M.Near x (V.ChartProjection W i j L)) :
    V.pointOrbitRank x - W.pointOrbitRank x ≤ V.data.a Y - W.data.a Y := by
  obtain ⟨hi, _⟩ := hnear.self
  obtain ⟨y, hy, hle, _, hgen⟩ := exists_generic_projection hs hx hnear
  let U := V.chartLieSpace hy
  let K := U ⊓ L.ker
  let d := fun t => Filtered.rank (parabolicSpace V.label (V.H i t)) K
  obtain ⟨z, _, hzi, hqz, hd, hzu, haz, hwz⟩ := hgen _ (V.near_filtered_rank_ge hs hi K)
  have hxle : V.chartLieSpace hi ≤ U := lieSpace_mono (V.markedGroup_rational hi) (V.markedGroup_rational hy) hle
  calc
    _ = Filtered.rank _ (V.chartLieSpace hi ⊓ L.ker) := hnear.self.increment hi
    _ ≤ d x := Filtered.rank_mono _ (inf_le_inf_right _ hxle)
    _ ≤ d z := hd
    _ = V.pointOrbitRank z - W.pointOrbitRank z := by rw [hqz.increment hzi, hzu]
    _ = _ := by rw [haz, hwz]

theorem increment_le_of_local_projections (hs : M.Smooth) (hle : Z ≤ Y)
    (h : ∀ x ∈ (Z : Set X), ∃ i j L, M.Near x (V.ChartProjection W i j L)) :
    V.data.a Z - W.data.a Z ≤ V.data.a Y - W.data.a Y := by
  obtain ⟨x, hx, he⟩ := (V.domain_isGreatest Z).1
  obtain ⟨i, j, L, hL⟩ := h x hx
  have ht := point_increment_le hs (hle hx) hL
  have ha := (W.domain_isGreatest Z).2 ⟨x, hx, rfl⟩
  omega

end ZilberPink.Coordinates.Variation
