import ZilberPink.OrbitPacketsCover
import ZilberPink.ParameterClopenCover

/-!
# A clopen part of a finite covering over a connected base
-/

namespace ZilberPink.SheetReturns

open Coordinates Set Filter Separation Precision.DiskMoments.FieldCover
open scoped Topology
noncomputable section

variable {n q : ℕ} {π : Fin n → Fin q} {b : ℕ}
open Topology

namespace CoordinateCover
variable (C : CoordinateCover π b)

theorem closed_map : IsClosedMap C.p := by
  classical
  intro K hK
  rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
  intro y hy
  let I := C.p ⁻¹' {y}
  have : Finite I := (C.finite y).to_subtype
  obtain ⟨-,U,hy',ho,-,H,hH⟩ := C.covering y
  let z : U := ⟨y,hy'⟩
  let t : C.base → U := fun a => if h : a ∈ U then ⟨a,h⟩ else z
  have ht : Tendsto t (𝓝 y) (𝓝 z) := by
    apply tendsto_subtype_rng.mpr
    exact tendsto_id.congr' ((ho.eventually_mem hy').mono fun a ha => by simp [t,ha])
  let f := fun (j : I) (a : U) => (H.symm (a,j)).val
  have hc (j : I) : Continuous (f j) :=
    continuous_subtype_val.comp (H.symm.continuous.comp (continuous_id.prodMk continuous_const))
  have hz (j : I) : f j z ∉ K := by
    intro h
    apply hy
    refine ⟨f j z,h,?_⟩
    change C.p (H.symm (z,j)).val = y
    rw [← hH,H.apply_symm_apply]
  have hh : ∀ᶠ a in 𝓝 y, ∀ j : I, f j (t a) ∉ K :=
    eventually_all.mpr fun j => ((hc j).tendsto z |>.comp ht).eventually (hK.isOpen_compl.mem_nhds (hz j))
  filter_upwards [ho.eventually_mem hy',hh] with a ha h
  rintro ⟨w,hw,rfl⟩
  let v : C.p ⁻¹' U := ⟨w,ha⟩
  have he : t (C.p w) = (H v).1 := by
    rw [show t (C.p w) = ⟨C.p w,ha⟩ from dif_pos ha]
    exact Subtype.ext (hH v).symm
  rw [he] at h
  exact h (H v).2 (by change (H.symm (H v)).val ∈ K; rwa [H.symm_apply_apply])

structure Part where
  carrier : Set (Vec q)
  subset : carrier ⊆ C.total
  clopen : IsClopen ((Subtype.val : C.total → Vec q) ⁻¹' carrier)
  nonempty : carrier.Nonempty

namespace Part
variable {C} (D : C.Part)

def cover [PreconnectedSpace C.base] : CoordinateCover π b := by
  let f := inclusion D.subset
  have he : range f = (Subtype.val : C.total → Vec q) ⁻¹' D.carrier := by
    ext y
    exact ⟨fun ⟨x,h⟩ => h ▸ x.property,fun h => ⟨⟨y.val,h⟩,rfl⟩⟩
  have ho : IsOpenEmbedding f := ⟨IsEmbedding.inclusion _,he.symm ▸ D.clopen.2⟩
  have hc : IsClosedEmbedding f := ⟨ho.isEmbedding,he.symm ▸ D.clopen.1⟩
  let p := C.p ∘ f
  have hs : IsClosedMap p := C.closed_map.comp hc.isClosedMap
  have hh : IsLocalHomeomorph p := C.covering.isLocalHomeomorph.comp ho.isLocalHomeomorph
  have hf (y) : (p ⁻¹' {y}).Finite ∧ (p ⁻¹' {y}).ncard ≤ b := by
    have h : f '' (p ⁻¹' {y}) ⊆ C.p ⁻¹' {y} := image_subset_iff.mpr Subset.rfl
    refine ⟨((C.finite y).subset h).of_finite_image ho.injective.injOn,?_⟩
    rw [← ncard_image_of_injective _ ho.injective]
    exact (ncard_le_ncard h (C.finite y)).trans (C.bound y)
  have hsur : Function.Surjective p := by
    have h : IsClopen (p '' univ) := ⟨hs _ isClosed_univ,hh.isOpenMap _ isOpen_univ⟩
    obtain ⟨v,hv⟩ := D.nonempty
    rw [← range_eq_univ,← image_univ]
    exact h.eq_univ ⟨_,⟨v,hv⟩,mem_univ _,rfl⟩
  exact ⟨C.base,D.carrier,p,fun x => C.projects (f x),
    Energy.Characters.Equation.finite_cover_of_closed hs hh (fun y => (hf y).1),hsur,fun y => (hf y).1,fun y => (hf y).2⟩

end Part
end CoordinateCover
end
end ZilberPink.SheetReturns
