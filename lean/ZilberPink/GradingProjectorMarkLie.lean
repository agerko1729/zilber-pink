import ZilberPink.GradingLieDimension
import ZilberPink.SmoothMarkedDescent
import ZilberPink.SmoothGroupPath

/-! A maximal point group can be marked above every point of the subvariety at the generic orbit rank. -/

namespace ZilberPink.Coordinates.GradingProjector

open Matrix Set Function Filter
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} (V : Variation M r) {Z : Subvariety X} {z x : X}

theorem exists_marked_group (hs : M.Smooth) (hz : z ∈ (Z : Set X)) (hm : V.dimPointLie z = V.data.g Z)
    (hx : x ∈ (Z : Set X)) :
    ∃ (e : RationalChange r) (G : Set (Mat r)) (hG : RationalGroup G), e.integral ∧
      (∀ v u, pairing (V.Q x) (e.l.mulVec v) (e.l.mulVec u) = pairing (V.Q z) v u) ∧
      e.act '' V.markedGroup z z = G ∧ V.markedGroup x x ⊆ G ∧
      Filtered.rank (parabolicSpace V.label (V.H x x)) (lieSpace hG) = V.data.a Z := by
  obtain ⟨y,hy,hiy,_,hi,hmy,_,hr⟩ :=
    V.exists_max_group_near_smooth hs hx (V.covers x) (V.openPatch x x (V.covers x))
  obtain ⟨γ,_,hg⟩ := (V.label_eq_iff_path_smooth hs le_rfl hz hy hm hmy).mp rfl
  let f := V.transition hiy (V.covers y)
  let g := V.transportChange γ
  have hf : f.act '' V.markedGroup y y = V.markedGroup x y :=
    f.pointGroup_eq (V.compatibility _ _ _ hiy (V.covers y))
  refine ⟨f.comp g,V.markedGroup x y,V.markedGroup_rational hiy,
    RationalChange.integral_comp (V.transition_integral _ _) (V.transportChange_integral γ),?_,?_,hi,hr⟩
  · intro v u
    change pairing _ ((f.l*g.l).mulVec v) ((f.l*g.l).mulVec u) = _
    rw [←mulVec_mulVec,←mulVec_mulVec]
    exact (V.isometry _ _ _ hiy (V.covers y) _ _).trans (V.transportChange_isometry γ _ _)
  · rw [show (f.comp g).act = f.act ∘ g.act from funext (f.comp_act g),image_comp,hg,hf]

theorem exists_marked_lie (hs : M.Smooth) (hz : z ∈ (Z : Set X)) (hm : V.dimPointLie z = V.data.g Z)
    (hx : x ∈ (Z : Set X)) :
    ∃ (e : RationalChange r) (R : Submodule ℂ (Mat r)), e.integral ∧
      (∀ v u, pairing (V.Q x) (e.l.mulVec v) (e.l.mulVec u) = pairing (V.Q z) v u) ∧
      e.act '' (V.pointLieSpace z : Set (Mat r)) = (R : Set (Mat r)) ∧
      RationalSpace R ∧ GradingLie.Closed R ∧ GradingLie.fiber V x ∈ R ∧
      Filtered.rank (parabolicSpace V.label (V.H x x)) R = V.data.a Z := by
  obtain ⟨e,G,hG,hi,hQ,he,hsub,hr⟩ := exists_marked_group V hs hz hm hx
  refine ⟨e,lieSpace hG,hi,hQ,?_,GradingLie.rational_lie hG,GradingLie.closed_lie hG,?_,hr⟩
  · have h : MapsTo e.reverse.act G (V.markedGroup z z) := by
      rw [←he]
      rintro _ ⟨T,hT,rfl⟩
      rwa [e.reverse_act]
    refine subset_antisymm (image_subset_iff.mpr (e.maps_lie (image_subset_iff.mp he.le))) ?_
    exact fun T hT => ⟨_,e.reverse.maps_lie h hT,e.act_reverse T⟩
  · exact lieSpace_mono (V.markedGroup_rational (V.covers x)) hG hsub
      (grade_mem_lie _ _ _ (V.polarized x x (V.covers x)).basis)

end
end ZilberPink.Coordinates.GradingProjector
