import ZilberPink.AATFormats
import ZilberPink.GenericHodgeVectors
import ZilberPink.SmoothGroupPath

/-!
# Intrinsic cost of the generic Hodge spaces of a subvariety
-/

namespace ZilberPink.Coordinates.Variation

open Set Tensor
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (Z : Subvariety X)

/-- Self-pairings of integral bases are bounded by $H^2$ at one point
of maximal group dimension. -/
def IntrinsicBound (H : ℕ) : Prop :=
  ∃ x ∈ (Z : Set X), V.dimPointLie x = V.data.g Z ∧
    LengthBound V.weight V.label (V.Q x) (V.H x x) H

theorem exists_intrinsicBound : ∃ H, V.IntrinsicBound Z H := by
  obtain ⟨x,hx,hg⟩ := (V.group_isGreatest Z).1
  obtain ⟨C,_,hC⟩ := lengthBound_of_pointBasisHeight V.weight V.label (V.Q x)
  exact ⟨_,x,hx,hg,hC (V.H x x)⟩

/-- The minimum is taken before selecting local markings or samples. -/
def intrinsicHeight : ℕ := by
  classical
  exact Nat.find (V.exists_intrinsicBound Z)

theorem intrinsicHeight_spec : V.IntrinsicBound Z (V.intrinsicHeight Z) := by
  classical
  exact Nat.find_spec (V.exists_intrinsicBound Z)

theorem intrinsicHeight_le {H : ℕ} (h : V.IntrinsicBound Z H) : V.intrinsicHeight Z ≤ H := by
  classical
  exact Nat.find_min' (V.exists_intrinsicBound Z) h

theorem two_le_intrinsicHeight : 2 ≤ V.intrinsicHeight Z := by
  obtain ⟨_,_,_,h⟩ := V.intrinsicHeight_spec Z
  exact h.1

variable {Z}

/-- One path identifying the maximal groups also identifies all the
integral spanning problems and preserves their length bounds. -/
theorem intrinsicBound_iff (hs : M.Smooth) {x : X} (hx : x ∈ (Z : Set X))
    (hm : V.dimPointLie x = V.data.g Z) (H : ℕ) :
    V.IntrinsicBound Z H ↔ LengthBound V.weight V.label (V.Q x) (V.H x x) H := by
  refine ⟨?_,fun h => ⟨x,hx,hm,h⟩⟩
  rintro ⟨y,hy,hg,h⟩
  obtain ⟨γ,_,ht⟩ := V.groupPath_to_maximal_smooth hs hy hx hm
  have he := (V.image_eq_iff_label_eq (V.covers y) (V.covers x) hg hm _ (image_subset_iff.mpr ht)).mpr rfl
  have hb := h.transport (V.transportChange γ) (V.transportChange_integral γ) (V.transportChange_isometry γ)
  exact hb.of_group_eq (V.polarized_transportedFrame γ) (V.polarized x x (V.covers x))
    ((V.pointGroup_transportedFrame γ).trans he)

theorem intrinsicBound_transport_iff (hs : M.Smooth) {x : X} (hx : x ∈ (Z : Set X))
    (hm : V.dimPointLie x = V.data.g Z) {P : Matrix (Fin r) (Fin r) ℚ}
    (e : RationalChange r) (he : e.integral)
    (hp : ∀ v u, pairing P (e.l.mulVec v) (e.l.mulVec u) = pairing (V.Q x) v u) (H : ℕ) :
    V.IntrinsicBound Z H ↔ LengthBound V.weight V.label P (e.l * V.H x x) H :=
  (V.intrinsicBound_iff hs hx hm H).trans (lengthBound_transport_iff e he hp H).symm

end
end ZilberPink.Coordinates.Variation
