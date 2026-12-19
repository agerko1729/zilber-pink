import ZilberPink.ACNPullback
import ZilberPink.MTGenericSection

/-!
# A regular generic marking in the image of a dominant map

The marking lies on a locally parametrized part of the
subvariety. The reference fiber may be anywhere on the base.
-/

namespace ZilberPink.Coordinates

noncomputable section

open PrincipalLevel
variable {r : ℕ}

namespace Variation

open Set
variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) {z : X} {Z : Subvariety X} {d : ℕ} {e : RationalChange r}

variable {Y : Type} [TopologicalSpace Y] [IrreducibleSpace Y] {m : ℕ} {N : ProjectiveModel Y m}
    {f : Y → X}

theorem exists_regular_genericMark_in_image (z : X) (hs : M.Smooth) (hf : N.RegularInCharts M f)
    (he : hf.imageClosure (whole Y) = Z) :
    ∃ (s : V.GenericMark z Z) (y : Y), f y = s.x ∧ ∃ k, Nonempty (M.LocalPlot (Z : Set X) s.x k) := by
  obtain ⟨x,hx,hn⟩ := hf.exists_near_image (whole Y)
  rw [he] at hx hn
  obtain ⟨E,hE,hZ,hreg⟩ := M.generic_immersedPlot Z
  have ht : M.point x ∈ closure (M.value ⁻¹' ((Z : Set X) \ E)) := by rwa [M.closure_diff hE hZ]
  let P := fun a => a ∈ (Z : Set X) → a ∈ f '' (whole Y : Set Y)
  have hp := (M.eventually_point_iff x (fun u => M.Near (M.value u) P)).mpr hn.near
  obtain ⟨u,hu,hp'⟩ := ((mem_closure_iff_frequently.mp ht).and_eventually hp).exists
  obtain ⟨w,hw,⟨hi,hwe⟩,hg,_⟩ :=
    V.exists_maxima_near hs hu.1 (hp'.and (M.near_of_isOpen hE.isOpen_compl hu.2))
  obtain ⟨v,_,hv⟩ := hi hw
  letI := M.pathConnected_points
  let γ := PathConnectedSpace.somePath (M.point w) (M.point z)
  let s : V.GenericMark z Z := ⟨w,hw,hg,V.transportChange γ,V.transportChange_integral γ,V.transportChange_isometry γ⟩
  obtain ⟨L⟩ := hreg w hw hwe
  exact ⟨s,v,hv,_,⟨L.toLocalPlot⟩⟩

end Variation

end

end ZilberPink.Coordinates
