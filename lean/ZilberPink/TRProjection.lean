import ZilberPink.TRRepresentation
import ZilberPink.CFTransfer

/-!
# Orbit ranks under local representations

At the center, the same group homomorphism acts on both
the point group and the larger generic group attained
nearby. Both derivative projections are strict for the
center's filtration. This comparison applies to arbitrary
nested closed irreducible subvarieties of the smooth base.
-/

namespace ZilberPink.Coordinates.Variation.LocalHodgeRepresentation

open Set
open scoped Matrix.Norms.Elementwise

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r s : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {W : Variation M s} (h : V.LocalHodgeRepresentation W)
    {x : X} {Y Z : Subvariety X}
include h

theorem orbit_le (Y : Subvariety X) : W.data.a Y ≤ V.data.a Y := by
  obtain ⟨x, hx, he⟩ := (W.domain_isGreatest Y).1
  obtain ⟨i, j, φ, hp⟩ := h x
  have hk := hp.self.projection.increment hp.self.1
  have hn := Filtered.rank_nonneg (parabolicSpace V.label (V.H i x))
    (V.chartLieSpace hp.self.1 ⊓ (fderiv ℂ φ 1).toLinearMap.ker)
  have ha := (V.domain_isGreatest Y).2 ⟨x, hx, rfl⟩
  omega

theorem max_of_max (hs : M.Smooth) (hx : x ∈ (Y : Set X)) (hm : V.pointOrbitRank x = V.data.a Y) :
    W.pointOrbitRank x = W.data.a Y := by
  obtain ⟨i, j, φ, hp⟩ := h x
  have ht := point_increment_le hs hx (hp.mono fun _ h' => h'.projection)
  have ha := (W.domain_isGreatest Y).2 ⟨x, hx, rfl⟩
  omega

theorem projectionRanks (hs : M.Smooth) (hle : Z ≤ Y) :
    Filtered.ProjectionRanks (V.data.a Z) (V.data.a Y) (W.data.a Z) (W.data.a Y) := by
  obtain ⟨x, hx, ha⟩ := (V.domain_isGreatest Z).1
  have hb := h.max_of_max hs hx ha
  obtain ⟨i, j, φ, hp⟩ := h x
  let L := (fderiv ℂ φ 1).toLinearMap
  obtain ⟨hi, hj, _, hc⟩ := hp.self
  have ht : M.Near x (V.ChartProjection W i j L) := hp.mono fun _ h' => h'.projection
  obtain ⟨_, _, hm, hst⟩ := ht.self
  obtain ⟨y, hy, hl, hr, hgen⟩ := exists_generic_projection hs (hle hx) ht
  let U := V.chartLieSpace hy
  let F := parabolicSpace V.label (V.H i x)
  let D := parabolicSpace W.label (W.H j x)
  let K := U ⊓ L.ker
  let T := U.map L
  have hv := V.near_filtered_rank_ge hs hi K
  have hw := W.near_filtered_rank_ge hs hj T
  obtain ⟨z, _, hzi, hq, ⟨hz, hkv, htw⟩, hzu, haz, hbz⟩ := hgen _ (hp.and (hv.and hw))

  have hyz : V.markedGroup i y ⊆ V.markedGroup i z :=
    (V.markedGroup_rational hzi).pointGroup_subset_of_lie (V.polarized i y hy).basis hzu.ge
  have hsU : Filtered.Strict L F D U :=
    (hz.2.2.1.restrict hyz).filtered_strict (V.markedGroup_rational hy) (V.polarized i x hi).basis
      ((torus_le_pointGroup _ _ _).trans hl) hc (W.polarized j x hj).basis
  have hky : Filtered.rank F K ≤ V.data.a Y - W.data.a Y := by
    rw [← haz, ← hbz, hq.increment hzi, hzu]
    exact hkv
  have hty : Filtered.rank D T ≤ W.data.a Y := by
    obtain ⟨_, hzj, ht', _⟩ := hq
    rw [← hbz, W.chart_orbitRank hzj, ← ht', hzu]
    exact htw
  have he : Filtered.rank D T = W.data.a Y := by
    have he' : Filtered.rank F U - Filtered.rank D T = Filtered.rank F K := hsU.rank_sub_image
    change Filtered.rank F U = _ at hr
    omega
  have hlu : V.chartLieSpace hi ≤ U := lieSpace_mono (V.markedGroup_rational hi) (V.markedGroup_rational hy) hl
  have hR := Filtered.ProjectionRanks.of_map L hlu hst hsU
  change Filtered.ProjectionRanks (Filtered.rank F _) (Filtered.rank F U)
    (Filtered.rank D _) (Filtered.rank D T) at hR
  rw [hm, he] at hR
  change Filtered.rank F U = _ at hr
  rw [hr] at hR
  rw [← ha, ← hb, V.chart_orbitRank hi, W.chart_orbitRank hj]
  exact hR

theorem increment (hs : M.Smooth) (hle : Z ≤ Y) :
    V.data.a Z - W.data.a Z ≤ V.data.a Y - W.data.a Y :=
  (h.projectionRanks hs hle).increment

theorem optima_subset (hs : M.Smooth) (A : Set (Subvariety X)) : optima W.data.e A ⊆ optima V.data.e A := by
  apply optima_subset_of_increments
  intro Z _ Y _ hlt
  have hi := h.increment hs hlt.le
  change (W.data.a Y - sdim Y) - (W.data.a Z - sdim Z) ≤
    (V.data.a Y - sdim Y) - (V.data.a Z - sdim Z)
  omega

theorem finiteOptima (hs : M.Smooth) (hV : V.FiniteOptima) : W.FiniteOptima :=
  fun A hA => (hV A hA).subset (h.optima_subset hs (inside A))

end ZilberPink.Coordinates.Variation.LocalHodgeRepresentation
