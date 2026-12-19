import ZilberPink.DyadicIndexMarkers
import ZilberPink.ACGMark

/-!
# Equal generic groups and the height comparison

A marking of the larger subvariety can be carried to the
smaller one at the same height when the generic dimensions
agree. Thus finitely many special envelopes suffice, even
without compactness or an arithmetic ambient model.
-/

namespace ZilberPink.Coordinates.Variation

open Set Tensor
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {z : X} {Y Z : Subvariety X}

theorem GenericMark.exists_of_le (s : V.GenericMark z Y) (hs : M.Smooth) (hle : Z ≤ Y)
    (hg : V.data.g Y = V.data.g Z) : ∃ t : V.GenericMark z Z, t.group = s.group ∧ t.height = s.height := by
  obtain ⟨x,hx,hm⟩ := (V.group_isGreatest Z).1
  obtain ⟨γ,_,hγ⟩ := V.groupPath_to_maximal_smooth hs (hle hx) s.mem s.generic
  let e := V.transportChange γ
  have ha : e.act '' V.markedGroup x x = V.markedGroup s.x s.x :=
    (V.image_eq_iff_label_eq (V.covers x) (V.covers s.x) hm s.generic e (image_subset_iff.mpr hγ)).mpr hg.symm
  let f := s.e.comp e
  have hp (v u) : pairing (V.Q z) (f.l.mulVec v) (f.l.mulVec u) = pairing (V.Q x) v u := by
    change pairing _ ((s.e.l*e.l).mulVec _) ((s.e.l*e.l).mulVec _) = _
    rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
    exact (s.isometry _ _).trans (V.transportChange_isometry γ _ _)
  let t : V.GenericMark z Z := ⟨x,hx,hm,f,RationalChange.integral_comp s.integral (V.transportChange_integral γ),hp⟩
  have he : f.act '' V.markedGroup x x = t.group := f.pointGroup_eq fun _ => (columnSpace_mul _ _ _).symm
  have ht : t.group = s.group := by
    rw [← he,show f.act = s.e.act ∘ e.act from funext (s.e.comp_act e),image_comp,ha]
    exact s.e.pointGroup_eq fun _ => (columnSpace_mul _ _ _).symm
  exact ⟨t,ht,basisHeight_eq_of_pointGroup_eq t.polarized s.polarized ht _ _⟩

theorem hasHeightComparison_of_finite_groups (V : Variation M r) (hs : M.Smooth)
    {S : Set (Subvariety X)} (hf : S.Finite)
    (hg : ∀ Z : Subvariety X, Chow.DefinedOverAlgebraics M.chow (Z : Set X) →
      ∃ Y ∈ S, Z ≤ Y ∧ V.data.g Y = V.data.g Z) : V.HasHeightComparison := by
  classical
  let z := Classical.choice (inferInstance : Nonempty X)
  choose s _ using fun Y => V.exists_regular_genericMark z Y hs
  obtain ⟨C,hC⟩ := (hf.image (fun Y => (s Y).height)).bddAbove
  apply V.hasHeightComparison_iff_marked_height.mpr
  refine ⟨z,C,fun Z hZ => ?_⟩
  obtain ⟨Y,hy,hle,he⟩ := hg Z hZ
  obtain ⟨t,_,ht⟩ := (s Y).exists_of_le hs hle he
  refine ⟨t,ht.le.trans ((hC (mem_image_of_mem _ hy)).trans ?_)⟩
  exact Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (Nat.le_add_right ..) _)

theorem hasHeightComparison_of_finite_special (V : Variation M r) (hs : M.Smooth)
    (hf : V.data.special.Finite) : V.HasHeightComparison :=
  V.hasHeightComparison_of_finite_groups hs hf (fun Z _ => V.exists_special_above hs.1 Z)

end
end ZilberPink.Coordinates.Variation
