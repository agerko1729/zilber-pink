import ZilberPink.ImageConclusion
import ZilberPink.ProjectivePaths
import ZilberPink.SmoothGroupPath

/-!
# Identification of the two formulations on a smooth base

The subvarieties in the comparisons may be singular. Group
transport stays inside the indicated subvariety. Period and
orbit dimensions are measured by holomorphic germs.
-/

namespace ZilberPink.Coordinates.Variation

open Set

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) {Z : Subvariety X} {x i : X}

theorem domain_realOrbit_of_max_group_smooth (hs : M.Smooth) (hx : x ∈ (Z : Set X))
    (hi : x ∈ V.patch i) (hm : V.dimPointLie x = V.data.g Z) :
    IsGreatest (orbitGermRanks V.label (realIdentityGroup (V.markedGroup i x)) (V.H i x))
      (V.data.a Z) := by
  rw [← V.orbit_of_max_group_smooth hs hx hm, V.chart_orbitRank hi]
  exact (V.markedGroup_rational hi).realOrbitRank_isGreatest
    (V.polarized i x hi) (torus_le_pointGroup _ _ _)

theorem genericByPaths_iff_smooth (hs : M.Smooth) :
    V.GenericByPaths Z x ↔ x ∈ (Z : Set X) ∧ V.dimPointLie x = V.data.g Z := by
  constructor
  · rintro ⟨hx, h⟩
    obtain ⟨y, hy, hm⟩ := (V.group_isGreatest Z).1
    obtain ⟨γ, _, hγ⟩ := h y hy
    have ht : y ∈ V.transported x (V.markedGroup x x) :=
      ⟨y, V.covers y, V.transportChange γ, V.transportChange_integral γ, V.transportChange_isometry γ, hγ⟩
    have hle : V.dimPointLie y ≤ V.dimPointLie x :=
      V.transported_rank (V.markedGroup_rational (V.covers x)) ht
    exact ⟨hx, le_antisymm ((V.group_isGreatest Z).2 ⟨x, hx, rfl⟩) (hm.symm.le.trans hle)⟩
  · rintro ⟨hx, hm⟩
    exact ⟨hx, fun y hy => V.groupPath_to_maximal_smooth hs hy hx hm⟩

theorem exists_genericByPaths_smooth (hs : M.Smooth) :
    ∃ x, V.GenericByPaths Z x := by
  obtain ⟨x, hx, hm⟩ := (V.group_isGreatest Z).1
  exact ⟨x, (V.genericByPaths_iff_smooth hs).mpr ⟨hx, hm⟩⟩

theorem pathSpecial_eq_smooth (hs : M.Smooth) :
    V.pathSpecial = V.data.special := by
  ext Z
  rw [V.special_iff_no_path_equivalence_smooth hs Z]
  constructor
  · intro h Y hY x hx y hy hm hn
    exact h Y hY x y ((V.genericByPaths_iff_smooth hs).mpr ⟨hx, hm⟩)
      ((V.genericByPaths_iff_smooth hs).mpr ⟨hy, hn⟩)
  · intro h Y hY x y hx hy
    obtain ⟨hx', hm⟩ := (V.genericByPaths_iff_smooth hs).mp hx
    obtain ⟨hy', hn⟩ := (V.genericByPaths_iff_smooth hs).mp hy
    exact h Y hY x hx' y hy' hm hn

/-- The defect exists and is independent of the reference fiber. -/
theorem imageDefect_iff_smooth (hs : M.Smooth)
    (z : X) (δ : ℤ) : V.imageDefect Z z δ ↔ δ = V.data.δ Z := by
  haveI := M.pathConnected_points
  have hper := V.periodImage_isGreatest Z z
  constructor
  · rintro ⟨x, hg, a, p, ha, hpr, rfl⟩
    obtain ⟨hx, hm⟩ := (V.genericByPaths_iff_smooth hs).mp hg
    rw [ha.unique (V.domain_realOrbit_of_max_group_smooth hs hx (V.covers x) hm), hpr.unique hper]
    rfl
  · rintro rfl
    obtain ⟨x, hx, hm⟩ := (V.group_isGreatest Z).1
    exact ⟨x, (V.genericByPaths_iff_smooth hs).mpr ⟨hx, hm⟩, V.data.a Z, V.data.p Z,
      V.domain_realOrbit_of_max_group_smooth hs hx (V.covers x) hm, hper, rfl⟩

theorem imageNumerical_eq_smooth (hs : M.Smooth) (z : X) :
    V.imageNumerical z = V.data.numerical := by
  ext Z
  change (Z ∈ V.pathSpecial ∧ ∃ δ b, V.imageDefect Z z δ ∧ V.imageDefect (whole X) z b ∧ δ < b) ↔
    Z ∈ V.data.special ∧ V.data.δ Z < V.data.δ (whole X)
  simp only [V.pathSpecial_eq_smooth hs, V.imageDefect_iff_smooth hs]
  constructor
  · rintro ⟨hs, _, _, rfl, rfl, h⟩
    exact ⟨hs, h⟩
  · rintro ⟨hs, h⟩
    exact ⟨hs, _, _, rfl, rfl, h⟩

theorem imageLocusConclusion_iff_smooth (hs : M.Smooth)
    (z : X) (A : Set X) : V.ImageLocusConclusion z A ↔ LocusConclusion V.data A := by
  rw [ImageLocusConclusion, V.imageNumerical_eq_smooth hs, V.pathSpecial_eq_smooth hs]
  rfl

end ZilberPink.Coordinates.Variation

namespace ZilberPink.Coordinates

/-- Definition by group paths and holomorphic germs in the
marked image. The second test uses an arbitrary closed input. -/
def ImageStrongFiniteness : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [IrreducibleSpace X] (n : ℕ) (M : ProjectiveModel X n),
    M.Smooth → ∀ (r : ℕ) (V : Variation M r) (z : X) (A : Set X), IsClosed A → V.ImageLocusConclusion z A

/-- Equivalence of two propositions. It does not assert either proposition. -/
theorem strongFiniteness_iff_image : StrongFiniteness ↔ ImageStrongFiniteness := by
  constructor
  · intro h X _ _ n M hs r V z A hA
    exact (V.imageLocusConclusion_iff_smooth hs z A).mpr (h X n M hs r V A hA)
  · intro h X _ _ n M hs r V A hA
    obtain ⟨z, _⟩ := (whole X).isIrreducible.nonempty
    exact (V.imageLocusConclusion_iff_smooth hs z A).mp (h X n M hs r V z A hA)

end ZilberPink.Coordinates
