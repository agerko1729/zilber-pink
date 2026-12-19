import ZilberPink.AABGeneric
import ZilberPink.AACDense

/-!
# Fundamental groups of generic opens

On any open set of complex coordinate space, deleting
a locally analytic exceptional set preserves surjectivity
on the fundamental group.
-/

namespace ZilberPink.PathCover

open Coordinates Set Filter ComplexGerms
open scoped Topology

variable {n : ℕ} {D U : Set (Vec n)}

theorem generic_localPaths (hD : IsOpen D) (ho : IsOpen U) (h : ∀ x ∈ D, U ∈ generic x) :
    LocalPaths ((Subtype.val : D → Vec n) ⁻¹' U) := by
  intro x W hW
  obtain ⟨B,hB,hs,hp⟩ := generic_path_ball ho (h x.val x.property)
    (hD.isOpenMap_subtype_val.image_mem_nhds hW)
  refine ⟨Subtype.val ⁻¹' B,continuous_subtype_val.continuousAt hB,fun y hy z hz => ?_⟩
  obtain ⟨γ,hγ⟩ := hp.joinedIn y.val hy z.val hz
  have hw (t) : γ t ∈ Subtype.val '' W := hs (hγ t).1
  have hd (t) : γ t ∈ D := by obtain ⟨a,_,ha⟩ := hw t; exact ha ▸ a.property
  let δ : Path y z :=
    { toFun := fun t => ⟨γ t,hd t⟩
      continuous_toFun := γ.continuous.subtype_mk _
      source' := Subtype.ext γ.source
      target' := Subtype.ext γ.target }
  refine ⟨δ,fun t => ⟨?_,(hγ t).2⟩⟩
  obtain ⟨a,ha,he⟩ := hw t
  exact (show a = δ t from Subtype.ext he) ▸ ha

theorem generic_surjective (hD : IsOpen D) (ho : IsOpen U) (h : ∀ x ∈ D, U ∈ generic x)
    (z : {u : D // u.val ∈ U}) :
    Function.Surjective (FundamentalGroup.map (⟨Subtype.val,continuous_subtype_val⟩ : C({u : D // u.val ∈ U},D)) z) := by
  have hd : Dense ((Subtype.val : D → Vec n) ⁻¹' U) := by
    intro x
    refine mem_closure_iff_nhds.mpr fun W hW => ?_
    have hw : Subtype.val '' W ∈ generic x.val := generic_le_nhds (hD.isOpenMap_subtype_val.image_mem_nhds hW)
    obtain ⟨_,⟨u,hu,rfl⟩,hv⟩ := (show ∀ᶠ y in generic x.val, y ∈ Subtype.val '' W ∧ y ∈ U from
      inter_mem hw (h x.val x.property)).exists
    exact ⟨u,hu,hv⟩
  exact dense_surjective (hasBasis_of_isOpen hD) hd (generic_localPaths hD ho h) z

end ZilberPink.PathCover
