import ZilberPink.MultisectionFinite
import ZilberPink.MultisectionCover

/-!
# Multisections of dominant regular maps

Every dominant map of smooth irreducible models admits a
smooth parametrization mapping to the source and covering
a nonempty Zariski open of the target with finite fibers.
-/

namespace ZilberPink.Coordinates

open Function Set
noncomputable section

variable {A B : ModelObj} {f : A.X → B.X} (hf : A.M.RegularInCharts B.M f)

theorem ProjectiveModel.RegularInCharts.exists_multisection (hd : DenseRange f) :
    Nonempty (Multisection hf) := by
  obtain ⟨C,g,j,hg,hj,hg',hm⟩ := hf.exists_minimal_dominant hd
  obtain ⟨U,ho,hn,hfin⟩ := Multisection.generic_finite (hf.comp hg) j hj hm
  let T := (f ∘ g) ⁻¹' U
  have ht : IsOpen T := ho.preimage (hf.comp hg).continuous
  have hne : T.Nonempty := by
    obtain ⟨a,ha⟩ := hn
    obtain ⟨_,hu,t,rfl⟩ := mem_closure_iff.mp (hg' a) U ho ha
    exact ⟨t,hu⟩
  letI := C.irreducible_openPart ht hne
  let D := C.openPart ht
  let i := (C.M.sameCoordinates_restrictOpen ht).regular
  have hi : DenseRange (Subtype.val : T → C.X) := by
    rw [DenseRange,Subtype.range_val]
    exact ModelObj.dense_open ht hne
  refine hf.multisection_of_finite (C := D) (hg.comp i) (hg'.comp hi (hf.comp hg).continuous) (fun t => ?_)
  by_cases h : t ∈ U
  · change ((Subtype.val : T → C.X) ⁻¹' ((f ∘ g) ⁻¹' {t})).Finite
    exact (hfin t h).preimage Subtype.val_injective.injOn
  refine finite_empty.subset (fun x hx => ?_)
  exact h ((show f (g x.val) = t from hx) ▸ x.property)

end
end ZilberPink.Coordinates
