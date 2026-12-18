import ZilberPink.GroupTransport
import ZilberPink.ImageRank
import ZilberPink.RealOrbitGerm
import ZilberPink.RegularBranches

/-!
# Locus finiteness in terms of paths and holomorphic flag germs

Group comparisons use paths in the larger subvariety. The period
image retains all filtrations transported to a reference fiber by
paths in the ambient base. Both ranks in the defect are maxima
of differential ranks of holomorphic frame germs modulo the flag
stabilizer. The closed input for the second locus is arbitrary.
-/

namespace ZilberPink.Coordinates.Variation

open Set

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) {Z : Subvariety X} {x : X}

/-- Every point group in the subvariety transports into the
group at x along some path in the subvariety. -/
def GenericByPaths (Z : Subvariety X) (x : X) : Prop :=
  x ∈ (Z : Set X) ∧ ∀ y ∈ (Z : Set X), V.GroupPath Z y x

/-- No path in a strictly larger subvariety identifies the two
generic groups in their endpoint markings. -/
def pathSpecial : Set (Subvariety X) :=
  {Z | ∀ Y : Subvariety X, Z < Y → ∀ x y, V.GenericByPaths Z x → V.GenericByPaths Y y →
    ∀ γ : Path (M.point x) (M.point y), range γ ⊆ M.value ⁻¹' (Y : Set X) →
      (V.transportChange γ).act '' V.markedGroup x x ≠ V.markedGroup y y}

/-- The difference of the maximal germ ranks in the real orbit
at a generic point and in the period image marked at z. -/
def imageDefect (Z : Subvariety X) (z : X) (δ : ℤ) : Prop :=
  ∃ x, V.GenericByPaths Z x ∧ ∃ a p : ℤ,
    IsGreatest (orbitGermRanks V.label (realIdentityGroup (V.markedGroup x x)) (V.H x x)) a ∧
    IsGreatest (flagGermRanks V.label (V.periodImage Z z)) p ∧ δ = a - p

variable [IrreducibleSpace X]

/-- Strict decrease of the defect relative to the whole base. -/
def imageNumerical (z : X) : Set (Subvariety X) :=
  {Z | Z ∈ V.pathSpecial ∧ ∃ δ b, V.imageDefect Z z δ ∧ V.imageDefect (whole X) z b ∧ δ < b}

/-- Finiteness of the maximal members, equality with their union
and closedness for each of the two loci. -/
def ImageLocusConclusion (z : X) (A : Set X) : Prop :=
  FiniteLocus (V.imageNumerical z) ∧ FiniteLocus (V.imageNumerical z ∪ (V.pathSpecial ∩ inside A))

theorem genericByPaths_iff (hc : AnalyticCover M (Z : Set X)) :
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
    exact ⟨hx, fun y hy => V.groupPath_to_maximal hc hy hx hm⟩

theorem exists_genericByPaths (hc : AnalyticCover M (Z : Set X)) :
    ∃ x, V.GenericByPaths Z x := by
  obtain ⟨x, hx, hm⟩ := (V.group_isGreatest Z).1
  exact ⟨x, (V.genericByPaths_iff hc).mpr ⟨hx, hm⟩⟩

theorem pathSpecial_eq (hc : ∀ Y : Subvariety X, AnalyticCover M (Y : Set X)) :
    V.pathSpecial = V.data.special := by
  ext Z
  rw [V.special_iff_no_path_equivalence Z (fun Y _ => hc Y)]
  constructor
  · intro h Y hY x hx y hy hm hn
    exact h Y hY x y ((V.genericByPaths_iff (hc Z)).mpr ⟨hx, hm⟩)
      ((V.genericByPaths_iff (hc Y)).mpr ⟨hy, hn⟩)
  · intro h Y hY x y hx hy
    obtain ⟨hx', hm⟩ := (V.genericByPaths_iff (hc Z)).mp hx
    obtain ⟨hy', hn⟩ := (V.genericByPaths_iff (hc Y)).mp hy
    exact h Y hY x hx' y hy' hm hn

/-- The defect exists and is independent of the reference fiber. -/
theorem imageDefect_iff [PathConnectedSpace M.Points] (hc : AnalyticCover M (Z : Set X))
    (z : X) (δ : ℤ) : V.imageDefect Z z δ ↔ δ = V.data.δ Z := by
  have hper := V.periodImage_isGreatest Z z
  constructor
  · rintro ⟨x, hg, a, p, ha, hpr, rfl⟩
    obtain ⟨hx, hm⟩ := (V.genericByPaths_iff hc).mp hg
    rw [ha.unique (V.domain_realOrbit_of_max_group hc hx (V.covers x) hm), hpr.unique hper]
    rfl
  · rintro rfl
    obtain ⟨x, hx, hm⟩ := (V.group_isGreatest Z).1
    exact ⟨x, (V.genericByPaths_iff hc).mpr ⟨hx, hm⟩, V.data.a Z, V.data.p Z,
      V.domain_realOrbit_of_max_group hc hx (V.covers x) hm, hper, rfl⟩

theorem imageNumerical_eq (hc : ∀ Y : Subvariety X, AnalyticCover M (Y : Set X)) (z : X) :
    V.imageNumerical z = V.data.numerical := by
  haveI : PathConnectedSpace M.Points := pathConnectedSpace_iff_univ.mpr
    ((hc (whole X)).isPathConnected_points (whole X).isIrreducible.nonempty)
  ext Z
  change (Z ∈ V.pathSpecial ∧ ∃ δ b, V.imageDefect Z z δ ∧ V.imageDefect (whole X) z b ∧ δ < b) ↔
    Z ∈ V.data.special ∧ V.data.δ Z < V.data.δ (whole X)
  simp only [V.pathSpecial_eq hc, V.imageDefect_iff (hc Z), V.imageDefect_iff (hc (whole X))]
  constructor
  · rintro ⟨hs, _, _, rfl, rfl, h⟩
    exact ⟨hs, h⟩
  · rintro ⟨hs, h⟩
    exact ⟨hs, _, _, rfl, rfl, h⟩

theorem imageLocusConclusion_iff (hc : ∀ Y : Subvariety X, AnalyticCover M (Y : Set X))
    (z : X) (A : Set X) : V.ImageLocusConclusion z A ↔ LocusConclusion V.data A := by
  rw [ImageLocusConclusion, V.imageNumerical_eq hc, V.pathSpecial_eq hc]
  rfl

/-- The same geometric and arithmetic hypotheses as for the
coordinate conclusion suffice in every reference fiber. -/
theorem imageConclusion_of_regular_comparisons (hs : M.Smooth)
    (hd : ∀ Y : Subvariety X, Nonempty (DominatingModel M (Y : Set X)))
    (hc : ∀ (s : ℕ) (W : Variation M s), W.weight = 0 → W.HasBoundedPresentation)
    (hb : V.RegularBranchBounds)
    (hf : ∀ Y : Subvariety X, Nonempty (ComparisonFamily V (Y : Set X)))
    (z : X) {A : Set X} (hA : IsClosed A) : V.ImageLocusConclusion z A := by
  have hcover (Y : Subvariety X) : AnalyticCover M (Y : Set X) := by
    obtain ⟨D⟩ := hd Y
    exact D.analyticCover
  exact (V.imageLocusConclusion_iff hcover z A).mpr
    (V.conclusion_of_regular_comparisons hs hd hc hb hf hA)

end ZilberPink.Coordinates.Variation
