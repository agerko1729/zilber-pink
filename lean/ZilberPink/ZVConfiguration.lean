import ZilberPink.ZVPunctures
import ZilberPink.ZVSmooth
import ZilberPink.ZVDiffeomorphism

/-!
# A neighborhood of a configuration of distinct points

The local motion extends to a family of plane
diffeomorphisms. Values far from the configuration
are immaterial and may be taken to be the identity.
-/

namespace ZilberPink.Energy.Cut.MotionBumps

open Set Filter Function
open scoped Topology

variable {I : Type*} [Fintype I] {q : I → ℂ} (B : MotionBumps q)

theorem exists_smooth_motions :
    ∃ e : (I → ℂ) → ℂ ≃ₜ ℂ, ∀ᶠ t in 𝓝 q,
      (e t : ℂ → ℂ) = B.motion t ∧ ContDiff ℝ 1 ((e t).symm : ℂ → ℂ) := by
  obtain ⟨S,hS,_,hb,_⟩ := uniform_motion_differential B.compact_disks (fun _ _ => B.smooth.contDiffAt)
    (Eventually.of_forall fun t _ hz => B.outside t hz) B.at_center
  have h (t : I → ℂ) : ∃ e : ℂ ≃ₜ ℂ, t ∈ S →
      (e : ℂ → ℂ) = B.motion t ∧ ContDiff ℝ 1 (e.symm : ℂ → ℂ) := by
    by_cases ht : t ∈ S
    · obtain ⟨e,he,hd⟩ := exists_diffeomorphism (B.smooth_plane t) (hb t ht)
      exact ⟨e,fun _ => ⟨he,hd⟩⟩
    exact ⟨Homeomorph.refl ℂ,fun h => (ht h).elim⟩
  choose e he using h
  exact ⟨e,mem_of_superset hS he⟩

end ZilberPink.Energy.Cut.MotionBumps
