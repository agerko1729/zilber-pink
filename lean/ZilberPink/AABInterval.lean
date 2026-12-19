import ZilberPink.AABMotion
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Transport from local plane motions on an interval

Continue the motion from the left endpoint. The set of
times reached is locally constant, by composing with
a local motion aligned at the meeting point.
-/

namespace ZilberPink.PathCover.PlaneMotion

open Filter Set unitInterval
open scoped Topology

variable {P : I → Set ℂ} {z : I → ℂ}

private def Reaches (P : I → Set ℂ) (z : I → ℂ) (a : I) : Prop :=
  ∃ E : PlaneMotion, (∀ w, E.map 0 w = w) ∧ ∀ t ≤ a, E.follows P z 0 t

private theorem Reaches.extend {a b c s t : I} {F : PlaneMotion}
    (h : ∀ u ∈ Icc b c, F.follows P z a u)
    (hs : s ∈ Icc b c) (ht : t ∈ Icc b c) (hr : Reaches P z s) : Reaches P z t := by
  obtain ⟨E,he,hE⟩ := hr
  let M := (E.time (fun u => min u s) (continuous_id.min continuous_const)).trans
    ((F.inverse.time (fun _ => s) continuous_const).trans
      (F.time (fun u => max u s) (continuous_id.max continuous_const)))
  have hm (u : I) (w : ℂ) : M.map u w = F.map (max u s) ((F.map s).symm (E.map (min u s) w)) := rfl
  have ha (u : I) (hu : u ≤ s) (w : ℂ) : M.map u w = E.map u w := by
    rw [hm,min_eq_left hu,max_eq_right hu,Homeomorph.apply_symm_apply]
  refine ⟨M,fun w => (ha 0 bot_le w).trans (he w),fun u hu => ?_⟩
  rcases le_total u s with hv | hv
  · simpa only [follows,ha u hv] using hE u hv
  have h₁ := h s hs
  have h₂ := h u ⟨hs.1.trans hv,hu.trans ht.2⟩
  have h₀ := hE s le_rfl
  constructor
  · intro w
    rw [hm,max_eq_left hv,min_eq_right hv,h₂.1,← h₁.1,Homeomorph.apply_symm_apply,h₀.1]
  · rw [hm,max_eq_left hv,min_eq_right hv,h₀.2,← h₁.2,Homeomorph.symm_apply_apply,h₂.2]

theorem exists_global
    (h : ∀ a, ∃ E : PlaneMotion, ∀ᶠ t in 𝓝 a, E.follows P z a t) :
    ∃ E : PlaneMotion, (∀ w, E.map 0 w = w) ∧ ∀ t, E.follows P z 0 t := by
  have hloc : IsLocallyConstant (Reaches P z) := by
    refine (IsLocallyConstant.iff_eventually_eq _).mpr fun a => ?_
    obtain ⟨E,hE⟩ := h a
    obtain ⟨b,c,ha,hbc,he⟩ := exists_Icc_mem_subset_of_mem_nhds hE
    filter_upwards [hbc] with t ht
    exact propext ⟨Reaches.extend he ht ha,Reaches.extend he ha ht⟩
  have h₀ : Reaches P z 0 := by
    refine ⟨refl,fun _ => rfl,fun t ht => ?_⟩
    have he : t = 0 := le_antisymm ht bot_le
    subst t
    exact ⟨fun _ => Iff.rfl,rfl⟩
  obtain ⟨E,he,hE⟩ := (hloc.apply_eq_of_preconnectedSpace 0 1).mp h₀
  exact ⟨E,he,fun t => hE t le_top⟩

end ZilberPink.PathCover.PlaneMotion
