import ZilberPink.TRComposition
import ZilberPink.GenericMarking

/-!
# Local representations on the generic groups

In the preferred markings at a point of a smooth irreducible
base, the same local map induces a surjection of generic
groups. It need not be a global map of local systems.
-/

namespace ZilberPink.Coordinates.Variation

open Set
open scoped Matrix.Norms.Elementwise

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r s : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) {W : Variation M s} {x : X}

theorem exists_genericGroup_near (hs : M.Smooth) {P : X → Prop} (hp : M.Near x P) :
    V.GroupGerm (whole X) x (V.genericGroup x) x ∧
      ∃ y, P y ∧ y ∈ V.patch x ∧ V.markedGroup x y = V.genericGroup x := by
  obtain ⟨A⟩ := hs.2.exists_local_plot x
  obtain ⟨y, _, hy, hi, hg, _, _, hj⟩ := V.local_control (Y := whole X) A (V.covers x) hp
  have he : V.markedGroup x y = V.genericGroup x := by
    refine Subset.antisymm ?_ (V.genericGroup_subset_of_germ hs hg)
    obtain ⟨γ, hγ⟩ := hj.symm
    let e := V.transition hi (V.covers y)
    have hh : e.act '' V.markedGroup y y = V.markedGroup x y :=
      e.pointGroup_eq (V.compatibility x y y hi (V.covers y))
    rw [← hh]
    rintro _ ⟨T, hT, rfl⟩
    refine ⟨y, γ, T, hT, ?_⟩
    rw [V.transportChange_in γ (fun t => (hγ t).2) hi (V.covers x), RationalChange.comp_act]
    change (V.transition (V.covers x) (V.covers x)).act (e.act T) = e.act T
    simp [RationalChange.act, transition, V.id_change x x (V.covers x)]
  exact ⟨he ▸ hg, y, hy, hi, he⟩

variable {V}

theorem LocalHodgeRepresentation.generic_surjection (h : V.LocalHodgeRepresentation W) (hs : M.Smooth) (x : X) :
    ∃ φ, M.Near x (V.ChartRepresentation W x x φ) ∧ RegularHom (V.genericGroup x) φ ∧
      φ '' V.genericGroup x = W.genericGroup x ∧
      (lieSpace (V.rational_genericGroup hs x)).map (fderiv ℂ φ 1).toLinearMap =
        lieSpace (W.rational_genericGroup hs x) := by
  obtain ⟨φ, hp⟩ := h.preferred x
  have hm (y) (hy : V.ChartRepresentation W x x φ y) : φ '' V.markedGroup x y = W.markedGroup x y :=
    hy.2.2.1.image_pointGroup (V.polarized _ _ hy.1).basis (W.polarized _ _ hy.2.1).basis hy.2.2.2
  have hw := (W.exists_genericGroup_near hs hp).1
  obtain ⟨hv, y, ⟨hy, hyw⟩, hi, he⟩ := V.exists_genericGroup_near hs (hp.and hw)
  have hr : RegularHom (V.genericGroup x) φ := he ▸ hy.2.2.1
  have hh : φ '' V.genericGroup x = W.genericGroup x := by
    apply Subset.antisymm
    · rw [← he, hm y hy]
      exact (hyw (mem_univ _)).2
    obtain ⟨_, z, ⟨hz, hzv⟩, _, hz'⟩ := W.exists_genericGroup_near hs (hp.and hv)
    rw [← hz', ← hm z hz]
    exact image_mono (hzv (mem_univ _)).2
  have hprime : (MatrixWords.vanishing (V.genericGroup x)).IsPrime := by
    rw [← he]
    exact MatrixWords.prime_pointGroup _ _ (V.polarized _ _ hi).basis
  exact ⟨φ, hp, hr, hh, hr.map_lieSpace_of_dense (V.rational_genericGroup hs x) hprime
    (W.rational_genericGroup hs x) (fun _ hT => hh.subset ⟨_, hT, rfl⟩)
    (by rw [hh]; exact MatrixWords.subset_affine _)⟩

end ZilberPink.Coordinates.Variation
