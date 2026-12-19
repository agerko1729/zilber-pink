import ZilberPink.ABMReference
import ZilberPink.AATComparison

/-!
# The generic orbit in the marking of a sample

The reference group is an integral isometric copy of a
group of maximal dimension on the subvariety. Its real
flag orbit contains the transported sample.
-/

namespace ZilberPink.Coordinates.Variation

open Set Tensor
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
    {n r : ℕ} {M : ProjectiveModel X n} (V : Variation M r) (hs : M.Smooth)
    {Z : Subvariety X} {x y : X}

include hs

theorem exists_transported_reference (hy : y ∈ (Z : Set X)) (γ : Path (M.point y) (M.point x)) :
    ∃ (H : Mat r) (hH : Polarized V.weight V.label (V.Q x) H),
      Filtered.rank (parabolicSpace V.label H)
        (lieSpace (rational_pointGroup V.weight V.label H hH.basis)) = V.data.a Z ∧
      (V.transportedFrame γ).val ∈ orbitFrames V.label (realIdentityGroup (pointGroup V.weight V.label H)) H ∧
      ∃ v ∈ (Z : Set X), V.dimPointLie v = V.data.g Z ∧ ∃ g : RationalChange r, g.integral ∧
        (∀ s t, pairing (V.Q x) (g.l.mulVec s) (g.l.mulVec t) = pairing (V.Q v) s t) ∧
        pointGroup V.weight V.label (V.transportedFrame γ).val ⊆ g.act '' V.markedGroup v v ∧
        pointGroup V.weight V.label H = g.act '' V.markedGroup v v ∧
        pointBasisHeight V.weight V.label H = pointBasisHeight V.weight V.label (g.l * V.H v v) := by
  obtain ⟨v,hv,hiv,_,hm,hsub,hr,ho⟩ := V.exists_orbit_reference hs hy (V.covers y) (V.openPatch _ _ (V.covers y))
  let e := V.transportChange γ
  let f := V.transition hiv (V.covers v)
  let g := e.comp f
  let H := e.l * V.H y v
  have hp (s t) : pairing (V.Q x) (g.l.mulVec s) (g.l.mulVec t) = pairing (V.Q v) s t := by
    change pairing _ ((e.l*f.l).mulVec _) ((e.l*f.l).mulVec _) = _
    rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
    exact (V.transportChange_isometry γ _ _).trans (V.isometry _ _ _ hiv (V.covers v) _ _)
  have hB := V.polarized_transportedFrame γ
  have hH : Polarized V.weight V.label (V.Q x) H :=
    (V.polarized _ _ hiv).of_rational_isometry hB e (V.transportChange_isometry γ)
  have he : e.act '' V.markedGroup y v = pointGroup V.weight V.label H :=
    e.pointGroup_eq (fun _ => (columnSpace_mul _ _ _).symm)
  have hf : f.act '' V.markedGroup v v = V.markedGroup y v := f.pointGroup_eq (V.compatibility _ _ _ hiv (V.covers v))
  have hg : g.act '' V.markedGroup v v = pointGroup V.weight V.label H := by
    rw [show g.act = e.act ∘ f.act from funext (e.comp_act f),image_comp,hf,he]
  refine ⟨H,hH,?_,e.mem_real_orbit_mul (image_subset_iff.mp he.le) ho,v,hv,hm,g,
    RationalChange.integral_comp (V.transportChange_integral γ) (V.transition_integral _ _),hp,?_,hg.symm,?_⟩
  · exact (e.rank_of_group_image (V.markedGroup_rational hiv) _ he _ _).trans hr
  · rw [hg,← he,V.pointGroup_transportedFrame]
    exact image_mono hsub
  apply basisHeight_eq_of_pointGroup_eq hH ((V.polarized _ _ (V.covers v)).of_rational_isometry hB g hp)
  exact hg.symm.trans (g.pointGroup_eq (fun _ => (columnSpace_mul _ _ _).symm))

end
end ZilberPink.Coordinates.Variation
