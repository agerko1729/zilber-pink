import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import ZilberPink.ZVConfiguration
import Mathlib.Topology.UnitInterval

/-!
# Continuous motions of the plane over the interval

Uniform compact support suffices for joint continuity
of the inverse maps. Composition and changing the
time parameter preserve this class.
-/

namespace ZilberPink.PathCover

open Set Function
open scoped Topology unitInterval

noncomputable section

structure PlaneMotion where
  map : I → ℂ ≃ₜ ℂ
  joint : Continuous (fun p : I × ℂ => map p.1 p.2)
  supported : ∃ K : Set ℂ, IsCompact K ∧ ∀ t z, z ∉ K → map t z = z

namespace PlaneMotion

variable (E F : PlaneMotion)

theorem joint_inverse : Continuous (fun p : I × ℂ => (E.map p.1).symm p.2) := by
  let u := fun p : I × ℂ => (p.1,E.map p.1 p.2)
  let v := fun p : I × ℂ => (p.1,(E.map p.1).symm p.2)
  have hu : Continuous u := continuous_fst.prodMk E.joint
  have hp : IsProperMap u := by
    obtain ⟨K,hK,h⟩ := E.supported
    refine isProperMap_iff_isCompact_preimage.mpr ⟨hu,fun B hB => ?_⟩
    refine ((isCompact_univ.prod hK).union hB).of_isClosed_subset (hB.isClosed.preimage hu) ?_
    rintro ⟨t,z⟩ hz
    by_cases he : z ∈ K
    · exact Or.inl ⟨mem_univ _,he⟩
    · exact Or.inr (by simpa only [mem_preimage,u,h t z he] using hz)
  have hv : Continuous v := by
    refine continuous_iff_isClosed.mpr fun S hS => ?_
    have he : v ⁻¹' S = u '' S := by
      ext p
      constructor
      · exact fun h => ⟨v p,h,by simp [u,v]⟩
      · rintro ⟨q,hq,rfl⟩; simpa [u,v] using hq
    rw [he]
    exact hp.isClosedMap S hS
  exact continuous_snd.comp hv

def refl : PlaneMotion :=
  ⟨fun _ => Homeomorph.refl ℂ,continuous_snd,∅,isCompact_empty,fun _ _ _ => rfl⟩

def inverse : PlaneMotion where
  map t := (E.map t).symm
  joint := E.joint_inverse
  supported := by
    obtain ⟨K,hK,h⟩ := E.supported
    exact ⟨K,hK,fun t z hz => (E.map t).injective ((E.map t).apply_symm_apply z |>.trans (h t z hz).symm)⟩

def trans : PlaneMotion where
  map t := (E.map t).trans (F.map t)
  joint := F.joint.comp (continuous_fst.prodMk E.joint)
  supported := by
    obtain ⟨A,hA,ha⟩ := E.supported
    obtain ⟨B,hB,hb⟩ := F.supported
    refine ⟨A ∪ B,hA.union hB,fun t z hz => ?_⟩
    simp only [Homeomorph.trans_apply,ha t z (fun h => hz (Or.inl h)),hb t z (fun h => hz (Or.inr h))]

def time (u : I → I) (h : Continuous u) : PlaneMotion where
  map t := E.map (u t)
  joint := E.joint.comp ((h.comp continuous_fst).prodMk continuous_snd)
  supported := by
    obtain ⟨K,hK,hg⟩ := E.supported
    exact ⟨K,hK,fun t => hg (u t)⟩

def follows (P : I → Set ℂ) (z : I → ℂ) (a t : I) : Prop :=
  (∀ w, E.map t w ∈ P t ↔ w ∈ P a) ∧ E.map t (z a) = z t

end PlaneMotion
end
end ZilberPink.PathCover
