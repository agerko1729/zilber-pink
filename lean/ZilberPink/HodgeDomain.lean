import ZilberPink.PathFlags
import ZilberPink.RealDomainAction
import ZilberPink.RealOrbitEquations

/-!
# The real period domain in the reference marking

Every splitting transported to the reference fiber, along any
path, gives a flag on one orbit of the real identity group.
The reference point itself need not have maximal group.
-/

namespace ZilberPink.Coordinates.Variation

open Set Filter unitInterval
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) {x y z : X}

/-- Polarized frames representing flags in the real orbit of
the generic group through the reference splitting. -/
def hodgeDomain (z : X) : Set (polarizedFrames V.weight V.label (V.Q z)) :=
  genericDomain V.weight V.label (V.Q z) (V.genericGroup z) (V.H z z)

theorem torus_subset_genericGroup (z : X) : hodgeTorus V.weight V.label (V.H z z) ⊆ V.genericGroup z := by
  simpa only [returningFrame_zero] using V.torus_returningFrame (.refl (M.point z)) 0

variable [IrreducibleSpace X] (hs : M.Smooth)
include hs

theorem transportedFrame_mem_hodgeDomain (γ : Path (M.point x) (M.point z)) :
    ⟨(V.transportedFrame γ).val, (V.polarized_transportedFrame γ).mem_polarizedFrames⟩ ∈
      V.hodgeDomain z := by
  have hG := V.rational_genericGroup hs z
  let F := V.returningFrame γ.symm
  let O := fun t => orbitFrames V.label (realIdentityGroup (V.genericGroup z)) (F t)
  have h (t) := V.polarized_returningFrame γ.symm t
  have ht (t) := V.torus_returningFrame γ.symm t
  have hc : IsLocallyConstant O := by
    refine (IsLocallyConstant.iff_eventually_eq O).mpr fun t => ?_
    obtain ⟨C, hC, he⟩ := V.returningFrame_local hs γ.symm t
    obtain ⟨hd, hf⟩ := he.self_of_nhds
    have hn := hG.eventually_real_orbit_of_containment (h t) (ht t) hd hf
    filter_upwards [he, hC.eventually hn] with s hfs hs'
    have hm := hs' ⟨F s, h s, hfs.2, ht s⟩
    exact hG.orbitFrames_eq_of_mem_real (h t).basis
      (mem_orbitFrames_of_step_eq (h s).basis (fun p => (hfs.2 p).symm) hm)
  have hm : F 1 ∈ O 1 := hG.mem_real_orbit_self (h 1).basis
  rw [hc.apply_eq_of_preconnectedSpace 1 0] at hm
  change (V.transportedFrame γ).val ∈ orbitFrames V.label (realIdentityGroup (V.genericGroup z)) (V.H z z)
  simpa only [F, O, returningFrame_zero, returningFrame_one, Path.symm_symm] using hm

/-- Any transported maximal point can serve as the center.
Its own transported point group defines the whole domain. -/
theorem hodgeDomain_eq_of_max (hm : V.dimPointLie x = V.data.g (whole X)) (γ : Path (M.point x) (M.point z)) :
    V.hodgeDomain z = genericDomain V.weight V.label (V.Q z)
      (pointGroup V.weight V.label (V.transportedFrame γ).val) (V.transportedFrame γ).val := by
  have he : V.genericGroup z = pointGroup V.weight V.label (V.transportedFrame γ).val :=
    (V.genericGroup_eq_transport hs hm γ).trans
      ((V.transportChange γ).pointGroup_eq (fun _ => (columnSpace_mul _ _ _).symm))
  have hh := (V.rational_genericGroup hs z).orbitFrames_eq_of_mem_real
    (V.polarized z z (V.covers z)).basis (V.transportedFrame_mem_hodgeDomain hs γ)
  unfold hodgeDomain genericDomain
  rw [← he, hh]

/-- A based loop preserves the orbit, even when the reference
point has extra Hodge tensors. -/
theorem monodromy_maps_hodgeDomain (e : RationalChange r) (he : e ∈ V.monodromyGroup z)
    (hQ : ∀ v u, pairing (V.Q z) (e.l.mulVec v) (e.l.mulVec u) = pairing (V.Q z) v u) :
    MapsTo (e.moveFrame hQ) (V.hodgeDomain z) (V.hodgeDomain z) := by
  have hg := V.rational_genericGroup hs z
  have hn := V.monodromy_maps_genericGroup z e he
  have hB := V.polarized z z (V.covers z)
  have hb : e.l * V.H z z ∈ orbitFrames V.label (realIdentityGroup (V.genericGroup z)) (V.H z z) := by
    obtain ⟨γ, rfl⟩ := he
    exact V.transportedFrame_mem_hodgeDomain hs γ
  exact fun _ h => e.maps_real_orbit_of_meeting hg hg hn hB.basis (hg.mem_real_orbit_self hB.basis) hb h

theorem monodromy_image_hodgeDomain (γ : Path (M.point z) (M.point z)) :
    (V.transportChange γ).moveFrame (V.transportChange_isometry γ) '' V.hodgeDomain z =
      V.hodgeDomain z := by
  apply Subset.antisymm
  · exact image_subset_iff.mpr (V.monodromy_maps_hodgeDomain hs _ ⟨γ, rfl⟩ _)
  · intro C hC
    let B := (V.transportChange γ.symm).moveFrame (V.transportChange_isometry γ.symm) C
    refine ⟨B, V.monodromy_maps_hodgeDomain hs _ ⟨γ.symm, rfl⟩ _ hC, Subtype.ext ?_⟩
    change (V.transportChange γ).l * ((V.transportChange γ.symm).l * C.val) = C.val
    rw [V.transportChange_symm_l, ← mul_assoc, RationalChange.lv, one_mul]

end ZilberPink.Coordinates.Variation
