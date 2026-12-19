import ZilberPink.GOCompactExtension

/-!
# Single-valued markings at infinity

A boundary marking is obtained by parallel transport when
every loop in some punctured neighborhood acts trivially.
Only this local condition on the integral local system is
required. It involves no Hodge-theoretic extension data.
-/

namespace ZilberPink.Coordinates.Variation

open Filter Set Topology
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    {U : Set X} {ho : IsOpen U} (V : Variation (M.restrictOpen ho) r)

def TrivialLocalMonodromy : Prop :=
  ∀ x ∉ U, ∃ W : Set X, M.Near x (· ∈ W) ∧
    ∀ y : U, ∀ γ : Path ((M.restrictOpen ho).point y) ((M.restrictOpen ho).point y),
      (∀ t, ((M.restrictOpen ho).value (γ t)).val ∈ W) → V.transportChange γ = 1

structure PunctureMark where
  W : Set X
  isOpen : IsOpen (M.value ⁻¹' W)
  Q : Matrix (Fin r) (Fin r) ℚ
  H : U → Mat r
  mark : U → RationalChange r
  integral : ∀ y : U, y.val ∈ W → (mark y).integral
  isometry : ∀ y : U, y.val ∈ W → ∀ v u, pairing Q ((mark y).l.mulVec v) ((mark y).l.mulVec u) = pairing (V.Q y) v u
  polarized : ∀ y : U, y.val ∈ W → Polarized V.weight V.label Q (H y)
  piece_eq : ∀ y : U, y.val ∈ W → ∀ p, (mark y).l.mulVec '' piece V.label (V.H y y) p = piece V.label (H y) p
  parallel : ∀ x y : U, ∀ γ : Path ((M.restrictOpen ho).point x) ((M.restrictOpen ho).point y),
    (∀ t, ((M.restrictOpen ho).value (γ t)).val ∈ W) → mark y * V.transportChange γ = mark x

private theorem openEmbedding : IsOpenEmbedding (M.sameCoordinates_restrictOpen ho).regular.onPoints := by
  refine ⟨(M.sameCoordinates_restrictOpen ho).isEmbedding_points,?_⟩
  have he : range (M.sameCoordinates_restrictOpen ho).regular.onPoints = M.value ⁻¹' U := by
    ext x
    exact ⟨fun ⟨y,he⟩ => he ▸ ((M.restrictOpen ho).value y).property,fun h => ⟨(M.restrictOpen ho).point ⟨_,h⟩,rfl⟩⟩
  rw [he]
  exact ho.preimage M.continuous_value

noncomputable def oldMark (i : U) : V.PunctureMark := by
  classical
  let N := M.restrictOpen ho
  let W := Subtype.val '' V.patch i
  have hi (y : U) : y.val ∈ W ↔ y ∈ V.patch i := by
    exact ⟨fun ⟨z,hz,he⟩ => Subtype.ext he ▸ hz,mem_image_of_mem _⟩
  let f := (M.sameCoordinates_restrictOpen ho).regular
  have hw : M.value ⁻¹' W = f.onPoints '' (N.value ⁻¹' V.patch i) := by
    ext x
    exact ⟨fun ⟨y,hy,he⟩ => ⟨N.point y,hy,congrArg M.point he⟩,fun ⟨y,hy,he⟩ => ⟨N.value y,hy,congrArg M.value he⟩⟩
  have ho' : IsOpen (M.value ⁻¹' W) := by
    rw [hw]
    exact openEmbedding.isOpenMap _ ((N.isOpen_points_iff _).mpr (V.openPatch i))
  let L := fun y => if h : y ∈ V.patch i then V.transition h (V.covers y) else 1
  have hl (y : U) (hy : y.val ∈ W) : L y = V.transition ((hi y).mp hy) (V.covers y) := dif_pos ((hi y).mp hy)
  refine ⟨W,ho',V.Q i,V.H i,L,?_,?_,fun y hy => V.polarized _ _ ((hi y).mp hy),?_,?_⟩
  · intro y hy
    rw [hl _ hy]
    exact V.transition_integral _ _
  · intro y hy
    rw [hl _ hy]
    exact V.isometry _ _ _ ((hi y).mp hy) (V.covers y)
  · intro y hy
    rw [hl _ hy]
    exact V.compatibility _ _ _ ((hi y).mp hy) (V.covers y)
  intro x y γ hγ
  have hx : x.val ∈ W := by simpa using hγ 0
  have hy : y.val ∈ W := by simpa using hγ 1
  rw [hl _ hx,hl _ hy,V.transportChange_in γ (fun t => (hi _).mp (hγ t)) ((hi _).mp hx) ((hi _).mp hy)]
  change _ * (V.transition (V.covers y) _ * V.transition _ (V.covers x)) = _
  rw [← mul_assoc,V.transition_mul,V.transition_self,one_mul]

theorem mem_oldMark (i y : U) : y.val ∈ (V.oldMark i).W ↔ y ∈ V.patch i :=
  ⟨fun ⟨_,h,he⟩ => Subtype.ext he ▸ h,mem_image_of_mem _⟩

theorem oldMark_mark (i y : U) (hy : y ∈ V.patch i) :
    (V.oldMark i).mark y = V.transition hy (V.covers y) := dif_pos hy

variable [IrreducibleSpace X] [Nonempty U]

theorem exists_join_puncture (hs : M.Smooth) {x : X} {W : Set X} (hx : M.Near x (· ∈ W)) :
    ∃ D : Set X, IsOpen (M.value ⁻¹' D) ∧ x ∈ D ∧ D ⊆ W ∧
      ∀ y z : U, y.val ∈ D → z.val ∈ D →
        JoinedIn {v | ((M.restrictOpen ho).value v).val ∈ W} ((M.restrictOpen ho).point y) ((M.restrictOpen ho).point z) := by
  obtain ⟨P,hP,hPW,h⟩ := M.exists_local_paths_in_open hs ho (nonempty_coe_sort.mp inferInstance) hx
  obtain ⟨K,hK,hoK,hx⟩ := mem_nhds_iff.mp ((M.eventually_point_iff _ (fun t => M.value t ∈ P)).mpr hP)
  let D := M.point ⁻¹' K
  have hD : D ⊆ P := fun y hy => hK hy
  refine ⟨D,hoK,hx,hD.trans hPW,fun y z hy hz => ?_⟩
  obtain ⟨γ,hγ⟩ := h _ ⟨hD hy,y.property⟩ _ ⟨hD hz,z.property⟩
  let f := (M.sameCoordinates_restrictOpen ho).regular
  have hh : range γ ⊆ M.value ⁻¹' range (Subtype.val : U → X) := by
    rw [Subtype.range_val]
    exact range_subset_iff.mpr fun t => (hγ t).2
  obtain ⟨δ,he⟩ := f.exists_lift_path (M.sameCoordinates_restrictOpen ho).isEmbedding_points γ hh
  rw [← he] at hγ
  exact ⟨δ,fun t => (hγ t).1⟩

end ZilberPink.Coordinates.Variation
