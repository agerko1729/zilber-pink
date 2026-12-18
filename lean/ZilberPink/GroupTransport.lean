import ZilberPink.GroupStepPath
import ZilberPink.IsometricTransport

/-!
# Point group containment by parallel transport

The path stays in the larger subvariety, including when a plot
passes through a singular point. The target has maximal group
dimension on the larger subvariety. The source may be any point.
-/

namespace ZilberPink.Coordinates.Variation

open Set

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) {Y Z : Subvariety X} {x y z : X}

/-- Parallel transport along some path in the indicated subvariety
carries the first group into the second in the endpoint markings. -/
def GroupPath (Y : Subvariety X) (x y : X) : Prop :=
  ∃ γ : Path (M.point x) (M.point y), range γ ⊆ M.value ⁻¹' (Y : Set X) ∧
    MapsTo (V.transportChange γ).act (V.markedGroup x x) (V.markedGroup y y)

variable {V}

theorem GroupPath.refl (hx : x ∈ (Y : Set X)) : V.GroupPath Y x x := by
  refine ⟨.refl (M.point x), ?_, ?_⟩
  · rintro _ ⟨_, rfl⟩
    exact hx
  · intro A hA
    simpa only [transportChange, latticeTransport_refl, RationalChange.ofLattice_refl_act] using hA

theorem GroupPath.trans (h : V.GroupPath Y x y) (h' : V.GroupPath Y y z) : V.GroupPath Y x z := by
  obtain ⟨γ, hγ, hg⟩ := h
  obtain ⟨η, hη, hh⟩ := h'
  refine ⟨γ.trans η, ?_, ?_⟩
  · rw [Path.trans_range]
    exact union_subset hγ hη
  · intro A hA
    rw [transportChange_trans, RationalChange.comp_act]
    exact hh (hg hA)

theorem MarkedStep.groupPath (h : V.MarkedStep Y x y) : V.GroupPath Y x y := by
  obtain ⟨i, γ, hi, hg⟩ := h.exists_path
  have hx : x ∈ V.patch i := by simpa only [Path.source, ProjectiveModel.value_point] using (hi 0).1
  have hy : y ∈ V.patch i := by simpa only [Path.target, ProjectiveModel.value_point] using (hi 1).1
  refine ⟨γ, ?_, ?_⟩
  · rintro _ ⟨t, rfl⟩
    exact (hi t).2
  · intro A hA
    rw [V.transportChange_in γ (fun t => (hi t).1) hx hy, RationalChange.comp_act]
    exact (V.transition (V.covers y) hy).maps_group (V.compatibility y i y (V.covers y) hy)
      (hg ((V.transition hx (V.covers x)).maps_group (V.compatibility i x x hx (V.covers x)) hA))

variable [IrreducibleSpace X] (V)

theorem groupPath_to_maximal (h : AnalyticCover M (Y : Set X))
    (hx : x ∈ (Y : Set X)) (hy : y ∈ (Y : Set X)) (hm : V.dimPointLie y = V.data.g Y) :
    V.GroupPath Y x y := by
  have hs := V.markedSteps_to_maximal h hx hy hm
  clear hy hm
  induction hs with
  | refl => exact GroupPath.refl hx
  | tail _ he ih => exact ih.trans he.groupPath

/-- The generic containment criterion using the monodromy of an
actual path. The endpoint markings are those chosen at the points. -/
theorem generic_containment_by_path (h : AnalyticCover M (Y : Set X)) (hle : Z ≤ Y)
    (hx : x ∈ (Z : Set X)) (hy : y ∈ (Y : Set X))
    (hZ : V.dimPointLie x = V.data.g Z) (hY : V.dimPointLie y = V.data.g Y) :
    ∃ γ : Path (M.point x) (M.point y), range γ ⊆ M.value ⁻¹' (Y : Set X) ∧
      let e := V.transportChange γ
      e.act '' V.markedGroup x x ⊆ V.markedGroup y y ∧
        (e.act '' V.markedGroup x x = V.markedGroup y y ↔ V.data.g Z = V.data.g Y) := by
  obtain ⟨γ, hγ, hg⟩ := V.groupPath_to_maximal h (hle hx) hy hY
  have hi : (V.transportChange γ).act '' V.markedGroup x x ⊆ V.markedGroup y y :=
    image_subset_iff.mpr hg
  exact ⟨γ, hγ, hi, V.image_eq_iff_label_eq (V.covers x) (V.covers y) hZ hY _ hi⟩

/-- For nested subvarieties, label equality is equivalent to
conjugacy by transport along some path in the larger one. -/
theorem label_eq_iff_path (h : AnalyticCover M (Y : Set X)) (hle : Z ≤ Y)
    (hx : x ∈ (Z : Set X)) (hy : y ∈ (Y : Set X))
    (hZ : V.dimPointLie x = V.data.g Z) (hY : V.dimPointLie y = V.data.g Y) :
    V.data.g Z = V.data.g Y ↔
      ∃ γ : Path (M.point x) (M.point y), range γ ⊆ M.value ⁻¹' (Y : Set X) ∧
        (V.transportChange γ).act '' V.markedGroup x x = V.markedGroup y y := by
  constructor
  · intro he
    obtain ⟨γ, hγ, _, hg⟩ := V.generic_containment_by_path h hle hx hy hZ hY
    exact ⟨γ, hγ, hg.mpr he⟩
  · rintro ⟨γ, _, hg⟩
    exact (V.image_eq_iff_label_eq (V.covers x) (V.covers y) hZ hY _ hg.le).mp hg

/-- Specialness as maximality for the generic point group, with
the endpoint fibers compared by actual parallel transport. -/
theorem special_iff_no_path_equivalence (Z : Subvariety X)
    (h : ∀ Y : Subvariety X, Z < Y → AnalyticCover M (Y : Set X)) :
    Z ∈ V.data.special ↔ ∀ Y : Subvariety X, Z < Y →
      ∀ x ∈ (Z : Set X), ∀ y ∈ (Y : Set X), V.dimPointLie x = V.data.g Z →
        V.dimPointLie y = V.data.g Y → ∀ γ : Path (M.point x) (M.point y),
          range γ ⊆ M.value ⁻¹' (Y : Set X) →
            (V.transportChange γ).act '' V.markedGroup x x ≠ V.markedGroup y y := by
  constructor
  · intro hs Y hY x hx y hy hm hn γ hγ he
    exact hs Y hY ((V.label_eq_iff_path (h Y hY) hY.le hx hy hm hn).mpr ⟨γ, hγ, he⟩).symm
  · intro hs Y hY he
    obtain ⟨x, hx, hm⟩ := (V.group_isGreatest Z).1
    obtain ⟨y, hy, hn⟩ := (V.group_isGreatest Y).1
    obtain ⟨γ, hγ, hg⟩ := (V.label_eq_iff_path (h Y hY) hY.le hx hy hm hn).mp he.symm
    exact hs Y hY x hx y hy hm hn γ hγ hg

end ZilberPink.Coordinates.Variation
