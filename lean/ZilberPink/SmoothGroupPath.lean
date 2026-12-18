import ZilberPink.RegularMaxima
import ZilberPink.SpecialComponent

/-!
# Generic point groups by paths on a smooth base

Move both endpoints to the regular part of the subvariety.
Its connected analytic cover supplies the middle segment.
The last segment can be reversed since the target already
has maximal group dimension.
-/

namespace ZilberPink.Coordinates.Variation

open Set

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {Y Z : Subvariety X} {i x y : X}

theorem GroupPath.mem_transported (h : V.GroupPath Y x y) :
    x ∈ V.transported y (V.markedGroup y y) := by
  obtain ⟨γ, _, hγ⟩ := h
  exact ⟨x, V.covers x, V.transportChange γ, V.transportChange_integral γ, V.transportChange_isometry γ, hγ⟩

variable [IrreducibleSpace X]

/-- Containment by transport out of a point of maximal group
dimension is equality, so the reverse path also gives containment. -/
theorem GroupPath.symm_of_max (h : V.GroupPath Y x y) (hm : V.dimPointLie x = V.data.g Y) :
    V.GroupPath Y y x := by
  have hle : V.dimPointLie x ≤ V.dimPointLie y :=
    V.transported_rank (V.markedGroup_rational (V.covers y)) h.mem_transported
  obtain ⟨γ, hγ, hg⟩ := h
  have hy : y ∈ (Y : Set X) := hγ ⟨1, γ.target⟩
  have hymax : V.dimPointLie y = V.data.g Y :=
    le_antisymm ((V.group_isGreatest Y).2 ⟨y, hy, rfl⟩) (hm.symm.le.trans hle)
  have he := (V.image_eq_iff_label_eq (V.covers x) (V.covers y) hm hymax _
    (image_subset_iff.mpr hg)).mpr rfl
  have hr : V.transportChange γ.symm = (V.transportChange γ).reverse := by
    apply RationalChange.eq_of_left_eq
    rw [transportChange, V.latticeTransport_symm]
    rfl
  refine ⟨γ.symm, by rwa [Path.symm_range], ?_⟩
  rw [hr, ← he]
  rintro _ ⟨T, hT, rfl⟩
  rwa [RationalChange.reverse_act]

variable (V)

private theorem groupPath_on_subset {S : Set X} (hr : V.RanksDominated Y S)
    (hc : AnalyticCover M S) (hx : x ∈ S) (hy : y ∈ S) (hm : V.dimPointLie y = V.data.g Y) :
    V.GroupPath Y x y := by
  have h := V.markedSteps_on_subset hr hc hx hy hm
  clear hy hm
  induction h with
  | refl => exact GroupPath.refl (hr.1 hx)
  | tail _ he ih => exact ih.trans he.groupPath

/-- Transport stays in the subvariety even if one or both endpoints are singular. -/
theorem groupPath_to_maximal_smooth (hs : M.Smooth)
    (hx : x ∈ (Y : Set X)) (hy : y ∈ (Y : Set X)) (hm : V.dimPointLie y = V.data.g Y) :
    V.GroupPath Y x y := by
  obtain ⟨E, hE, hn, hreg⟩ := M.generic_immersedPlot Y
  have hr := V.ranksDominated_diff hs hE hn hreg
  have hc : AnalyticCover M ((Y : Set X) \ E) := by
    apply M.analyticCover_diff hE
    intro t ht he
    obtain ⟨P⟩ := hreg t ht he
    exact ⟨_, ⟨P.toLocalPlot⟩⟩
  obtain ⟨a, ha, _, _, _, hxa, _⟩ := V.regular_control_max hs hx (V.covers x) hE hn hreg
  obtain ⟨b, hb, _, hbm, _, hyb, _⟩ := V.regular_control_max hs hy (V.covers y) hE hn hreg
  exact (hxa.trans (V.groupPath_on_subset hr hc ha hb hbm)).trans (hyb.symm_of_max hm)

theorem subset_transported_of_max_smooth (hs : M.Smooth)
    (hy : y ∈ (Y : Set X)) (hi : y ∈ V.patch i) (hm : V.dimPointLie y = V.data.g Y) :
    (Y : Set X) ⊆ V.transported i (V.markedGroup i y) := by
  intro x hx
  exact V.transported_subset_of_mem (V.covers y) (V.mem_transported hi Subset.rfl)
    (V.groupPath_to_maximal_smooth hs hx hy hm).mem_transported

theorem generic_containment_by_path_smooth (hs : M.Smooth) (hle : Z ≤ Y)
    (hx : x ∈ (Z : Set X)) (hy : y ∈ (Y : Set X))
    (hZ : V.dimPointLie x = V.data.g Z) (hY : V.dimPointLie y = V.data.g Y) :
    ∃ γ : Path (M.point x) (M.point y), range γ ⊆ M.value ⁻¹' (Y : Set X) ∧
      let e := V.transportChange γ
      e.act '' V.markedGroup x x ⊆ V.markedGroup y y ∧
        (e.act '' V.markedGroup x x = V.markedGroup y y ↔ V.data.g Z = V.data.g Y) := by
  obtain ⟨γ, hγ, hg⟩ := V.groupPath_to_maximal_smooth hs (hle hx) hy hY
  have hi : (V.transportChange γ).act '' V.markedGroup x x ⊆ V.markedGroup y y :=
    image_subset_iff.mpr hg
  exact ⟨γ, hγ, hi, V.image_eq_iff_label_eq (V.covers x) (V.covers y) hZ hY _ hi⟩

theorem label_eq_iff_path_smooth (hs : M.Smooth) (hle : Z ≤ Y)
    (hx : x ∈ (Z : Set X)) (hy : y ∈ (Y : Set X))
    (hZ : V.dimPointLie x = V.data.g Z) (hY : V.dimPointLie y = V.data.g Y) :
    V.data.g Z = V.data.g Y ↔
      ∃ γ : Path (M.point x) (M.point y), range γ ⊆ M.value ⁻¹' (Y : Set X) ∧
        (V.transportChange γ).act '' V.markedGroup x x = V.markedGroup y y := by
  constructor
  · intro he
    obtain ⟨γ, hγ, _, hg⟩ := V.generic_containment_by_path_smooth hs hle hx hy hZ hY
    exact ⟨γ, hγ, hg.mpr he⟩
  · rintro ⟨γ, _, hg⟩
    exact (V.image_eq_iff_label_eq (V.covers x) (V.covers y) hZ hY _ hg.le).mp hg

theorem special_iff_no_path_equivalence_smooth (hs : M.Smooth) (Z : Subvariety X) :
    Z ∈ V.data.special ↔ ∀ Y : Subvariety X, Z < Y →
      ∀ x ∈ (Z : Set X), ∀ y ∈ (Y : Set X), V.dimPointLie x = V.data.g Z →
        V.dimPointLie y = V.data.g Y → ∀ γ : Path (M.point x) (M.point y),
          range γ ⊆ M.value ⁻¹' (Y : Set X) →
            (V.transportChange γ).act '' V.markedGroup x x ≠ V.markedGroup y y := by
  constructor
  · intro hz Y hY x hx y hy hm hn γ hγ he
    exact hz Y hY ((V.label_eq_iff_path_smooth hs hY.le hx hy hm hn).mpr ⟨γ, hγ, he⟩).symm
  · intro hz Y hY he
    obtain ⟨x, hx, hm⟩ := (V.group_isGreatest Z).1
    obtain ⟨y, hy, hn⟩ := (V.group_isGreatest Y).1
    obtain ⟨γ, hγ, hg⟩ := (V.label_eq_iff_path_smooth hs hY.le hx hy hm hn).mp he.symm
    exact hz Y hY x hx y hy hm hn γ hγ hg

end ZilberPink.Coordinates.Variation
