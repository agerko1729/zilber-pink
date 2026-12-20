import ZilberPink.JointGrowthLists
import ZilberPink.MTListPullback
import ZilberPink.SmoothPiece

/-!
# Growth on the closure of a regular image

This allows the growth on a singular input to be computed on
any smooth dense open piece, including after a change of coordinates.
-/

namespace ZilberPink.Coordinates.JointGrowth

open Set WeightedVariation
noncomputable section
variable {A B : ModelObj} {w : ℤ} (W : WeightedVariation B.M w)
    {f : A.X → B.X} (hf : A.M.RegularInCharts B.M f)

theorem samples_pullback (L : List A.X) : samples (pullback hf W) L = pullback hf (samples W (L.map f)) := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    rw [List.map_cons,samples,samples,ih,pullback_plus]
    rfl

theorem size_pullback (L : List A.X) : size (pullback hf W) L = size W (L.map f) := by
  let x := Classical.arbitrary A.X
  rw [size_eq _ L x,samples_pullback,size_eq _ _ (f x)]
  rfl

theorem width_pullback (Z : Subvariety A.X) (L : List A.X) :
    width (pullback hf W) Z L = width W (hf.imageClosure Z) (L.map f) := by
  have he : adjoin (pullback hf W) L = pullback hf (adjoin W (L.map f)) := by
    rw [adjoin,samples_pullback,adjoin,pullback_plus]
  rw [width_domain,width_domain,he,size_pullback]
  exact congrArg (· - size W (L.map f)) ((adjoin W (L.map f)).V.pullback_ranks hf B.smooth Z).2

theorem slope_pullback_le {S : Set A.X} (hs : S.Nonempty) {T : Set B.X} (ht : MapsTo f S T) :
    slope (pullback hf W) S ≤ slope W T := by
  apply (slope_iff_lists W T (hs.image f |>.mono (image_subset_iff.mpr ht)) _).mpr
  intro n
  obtain ⟨L,hl,hL,he⟩ := (slope_iff_lists (pullback hf W) S hs _).mp le_rfl n
  refine ⟨L.map f, by rw [List.length_map,hl],?_,he.trans_eq (size_pullback W hf L)⟩
  intro x hx
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
  exact ht (hL _ hy)

theorem slope_pullback (Z : Subvariety A.X) :
    slope (pullback hf W) Z = slope W (hf.imageClosure Z) := by
  have hu : MapsTo f (Z : Set A.X) (hf.imageClosure Z : Set B.X) := fun y hy => subset_closure (mem_image_of_mem f hy)
  apply le_antisymm (slope_pullback_le W hf Z.isIrreducible.1 hu)
  obtain ⟨L,hL⟩ := slope_attained (pullback hf W) Z Z.isIrreducible.1
  rw [← hL,width_pullback]
  exact slope_le_width W _ (hf.imageClosure Z).isIrreducible.1 _

theorem slope_piece {Y : Subvariety B.X} (P : SmoothPiece B Y) :
    slope W Y = slope (pullback P.regular W) univ := by
  have he : P.regular.imageClosure (whole P.B.X) = Y := by
    apply SetLike.coe_injective
    change closure (P.val '' univ) = (Y : Set B.X)
    rw [image_univ,P.closure_range]
  have h := slope_pullback W P.regular (whole P.B.X)
  rw [he] at h
  exact h.symm

end
end ZilberPink.Coordinates.JointGrowth
