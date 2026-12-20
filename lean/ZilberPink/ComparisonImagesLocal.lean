import ZilberPink.ComparisonImagesHeight
import ZilberPink.AATComparison
import ZilberPink.SmoothMarkedDescent
import ZilberPink.TRRepresentation

/-!
# Intrinsic height under local linear maps of point Lie spaces

The same linear map must work throughout a neighborhood in a
fixed pair of markings. It may change between neighborhoods.
The local estimate covers every subvariety meeting a sufficiently
small neighborhood, including at singular and nongeneric points.
-/

namespace ZilberPink.Coordinates.Variation

open Set Tensor IntegralImages
open scoped Matrix.Norms.Elementwise
noncomputable section

variable {X : Type} [TopologicalSpace X] {n r s : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (W : Variation M s)

def LinearLieImage (i j : X) (L : Mat r →ₗ[ℂ] Mat s) (x : X) : Prop :=
  ∃ hi : x ∈ V.patch i, ∃ hj : x ∈ W.patch j, (V.chartLieSpace hi).map L = W.chartLieSpace hj

def LocalLinearLieImage : Prop := ∀ x, ∃ i j L, M.Near x (V.LinearLieImage W i j L)

variable {V W} {i j x : X} {L : Mat r →ₗ[ℂ] Mat s}

theorem LocalHodgeRepresentation.linearLieImage (h : V.LocalHodgeRepresentation W) :
    V.LocalLinearLieImage W := by
  intro x
  obtain ⟨i,j,φ,hφ⟩ := h x
  refine ⟨i,j,(fderiv ℂ φ 1).toLinearMap,hφ.mono fun y hy => ?_⟩
  obtain ⟨hi,hj,he,_⟩ := hy.projection
  exact ⟨hi,hj,he⟩

variable [IrreducibleSpace X]

theorem exists_joint_max_of_linear_image (hs : M.Smooth) {Z : Subvariety X} (hx : x ∈ (Z : Set X))
    (he : M.Near x (V.LinearLieImage W i j L)) {P : X → Prop} (hP : M.Near x P) :
    ∃ y ∈ (Z : Set X), P y ∧ V.LinearLieImage W i j L y ∧
      V.dimPointLie y = V.data.g Z ∧ W.dimPointLie y = W.data.g Z := by
  obtain ⟨_,hj,_⟩ := he.self
  obtain ⟨z,hz,hjz,hn,_,hm,_,_⟩ := W.exists_max_group_near_smooth hs hx hj (he.and hP).near
  obtain ⟨hiz,_,h₁⟩ := hn.self.1
  obtain ⟨y,hy,hiy,⟨ht,hp⟩,hg,hmax,_,_⟩ := V.exists_max_group_near_smooth hs hz hiz hn
  refine ⟨y,hy,hp,ht,hmax,le_antisymm ((W.group_isGreatest Z).2 ⟨y,hy,rfl⟩) ?_⟩
  obtain ⟨_,hjy,h₂⟩ := ht
  have hw : W.chartLieSpace hjz ≤ W.chartLieSpace hjy := by
    rw [← h₁,← h₂]
    exact Submodule.map_mono (lieSpace_mono _ _ hg)
  rw [← hm]
  change Module.finrank ℂ (W.pointLieSpace z) ≤ Module.finrank ℂ (W.pointLieSpace y)
  rw [W.chart_finrank hjz,W.chart_finrank hjy]
  exact Submodule.finrank_mono hw

theorem near_height_of_linear_image (hs : M.Smooth) (h : M.Near x (V.LinearLieImage W i j L)) :
    ∃ N : ℕ, M.Near x (fun y => ∀ Z : Subvariety X, y ∈ (Z : Set X) →
      W.intrinsicHeight Z ≤ (2+V.intrinsicHeight Z)^N) := by
  obtain ⟨hi,hj,_⟩ := h.self
  obtain ⟨c,hc⟩ := V.near_marked_heights hs hi
  obtain ⟨d,hd⟩ := W.near_marked_heights hs hj
  let p := basisFormats s (MatrixWords.characterDegree W.weight W.label)
  obtain ⟨N,hN⟩ := basisHeight_map L V.weight V.label p.1 p.2
  refine ⟨d+(c+2)*N,(h.near.and (hc.and hd).near).mono fun y hy Z hz => ?_⟩
  obtain ⟨v,hv,⟨h₁,h₂⟩,⟨hiv,hjv,he⟩,hf,hg⟩ := exists_joint_max_of_linear_image hs hz hy.1 hy.2
  have ht : pointBasisHeight W.weight W.label (W.H j v) ≤ (2+pointBasisHeight V.weight V.label (V.H i v))^N :=
    hN (V.polarized i v hiv) (W.polarized j v hjv) he
  apply le_trans (h₂ Z hv hjv hg).2
  apply le_trans _ (mul_pow_le (Nat.le_add_right ..) d ((c+2)*N))
  apply Nat.mul_le_mul_left
  rw [pow_mul]
  exact ht.trans (Nat.pow_le_pow_left ((Nat.add_le_add_left (h₁ Z hv hiv hf).1 2).trans (add_mul_le c _)) _)

theorem LocalLinearLieImage.near_height (h : V.LocalLinearLieImage W) (hs : M.Smooth) (x : X) :
    ∃ N : ℕ, M.Near x (fun y => ∀ Z : Subvariety X, y ∈ (Z : Set X) →
      W.intrinsicHeight Z ≤ (2+V.intrinsicHeight Z)^N) := by
  obtain ⟨_,_,_,he⟩ := h x
  exact near_height_of_linear_image hs he

end
end ZilberPink.Coordinates.Variation
