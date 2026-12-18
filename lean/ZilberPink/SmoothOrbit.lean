import ZilberPink.OrbitEquations
import ZilberPink.RegularMaxima

/-!
# Maximal orbit dimension on a smooth base

At a center of maximal orbit dimension the local orbit equations
on an accumulating sheet have no coordinates. The point group at
the center therefore contains the nearby groups on that sheet,
including a group of maximal dimension.
-/

namespace ZilberPink.Coordinates.Variation

open Filter Set
open scoped Topology

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} (V : Variation M r) (hs : M.Smooth)
    {Y Z : Subvariety X} {x : X}

include hs in
theorem group_of_max_orbit_smooth (hx : x ∈ (Y : Set X)) (he : V.pointOrbitRank x = V.data.a Y) :
    V.dimPointLie x = V.data.g Y := by
  obtain ⟨E, hE, hn, hreg⟩ := M.generic_immersedPlot Y
  have hi := V.covers x
  obtain ⟨y, _, hy, _, _, _, hle, hr, hcl⟩ := V.regular_control_max hs hx hi hE hn hreg
  obtain ⟨k, F, _, _, hk, hnear⟩ := V.exists_orbit_equations hs hi (V.markedGroup_rational hy) hle
  change (k : ℤ) = Filtered.rank (parabolicSpace V.label (V.H x x)) (V.chartLieSpace hy) -
    V.pointOrbitRank x at hk
  have hz : k = 0 := by rw [hr, he, sub_self] at hk; omega
  subst k
  let P := fun z => V.markedGroup x z ⊆ V.markedGroup x y → z ∈ V.flagOrbit x x
  have hp : M.Near x P := hnear.mono fun _ h hsub => (h hsub).mp (Subsingleton.elim _ _)
  have hp' := (M.eventually_point_iff x (fun u => M.Near (M.value u) P)).mpr hp.near
  obtain ⟨u, hu, hpu⟩ := ((mem_closure_iff_frequently.mp hcl).and_eventually hp').exists
  obtain ⟨z, hzY, ⟨hpz, hsub⟩, hg, _⟩ := V.exists_maxima_near hs hu.1 (hpu.and hu.2.2)
  obtain ⟨hz, T, hT, hf⟩ := hpz (hsub hzY).2
  have hzx : V.markedGroup x z ⊆ V.markedGroup x x :=
    pointGroup_le_of_flag_orbit (V.markedGroup_rational hi) (V.polarized x x hi)
      (V.polarized x z hz) (torus_le_pointGroup _ _ _) hT hf
  exact le_antisymm ((V.group_isGreatest Y).2 ⟨x, hx, rfl⟩)
    (hg.symm.le.trans (V.rank_le_of_marked_subset hz hi hzx).1)

include hs in
theorem max_orbit_iff_max_group_smooth (hx : x ∈ (Y : Set X)) :
    V.pointOrbitRank x = V.data.a Y ↔ V.dimPointLie x = V.data.g Y :=
  ⟨V.group_of_max_orbit_smooth hs hx, V.orbit_of_max_group_smooth hs hx⟩

include hs in
theorem group_eq_of_domain_eq_smooth (hle : Z ≤ Y) (he : V.data.a Z = V.data.a Y) :
    V.data.g Z = V.data.g Y := by
  apply le_antisymm (V.group_mono hle)
  obtain ⟨x, hx, h⟩ := (V.domain_isGreatest Z).1
  exact (V.group_isGreatest Z).2 ⟨x, hx, V.group_of_max_orbit_smooth hs (hle hx) (h.trans he)⟩

include hs in
theorem domain_eq_iff_group_eq_smooth (hle : Z ≤ Y) :
    V.data.a Z = V.data.a Y ↔ V.data.g Z = V.data.g Y :=
  ⟨V.group_eq_of_domain_eq_smooth hs hle, V.domain_eq_smooth hs hle⟩

include hs in
/-- A special subvariety has smaller orbit dimension than every
strict enlargement. Neither subvariety needs to be smooth. -/
theorem domain_lt_of_special_smooth (hZ : Z ∈ V.data.special) (hlt : Z < Y) :
    V.data.a Z < V.data.a Y :=
  lt_of_le_of_ne (V.domain_mono hlt.le)
    (fun he => hZ Y hlt (V.group_eq_of_domain_eq_smooth hs hlt.le he).symm)

end ZilberPink.Coordinates.Variation
