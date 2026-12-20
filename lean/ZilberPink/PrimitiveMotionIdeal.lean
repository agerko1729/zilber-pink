import ZilberPink.JointDominanceIdeal
import ZilberPink.MAInvariant
import ZilberPink.JointDominanceAction

/-!
# Rational adjoint subrepresentations are Hodge subsystems
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open EndHodge
namespace Variation

variable {A : ModelObj} {r : ℕ} (V : Variation A.M r) (z : A.X)

/-- No proper nonzero rational invariant subspace under the full
algebraic monodromy group on its Lie algebra. This allows the zero
algebra and does not impose absolute irreducibility. -/
def NoProperAdjointSubspace : Prop :=
  ∀ U : Submodule ℂ (Mat r), RationalSpace U → U ≤ lieSpace (V.rational_algebraicMonodromy z) →
    V.algebraicMonodromy z ⊆ normalizer U → U = ⊥ ∨ U = lieSpace (V.rational_algebraicMonodromy z)

theorem exists_invariantSubsystem {U : Submodule ℂ (Mat r)} (hr : RationalSpace U)
    (hU : U ≤ lieSpace (V.rational_algebraicMonodromy z)) (hG : V.algebraicMonodromy z ⊆ normalizer U) :
    ∃ (s : ℕ) (E : IntegralEmbedding (r*r) s), E.space = subspace U ∧
      Nonempty ((V.based A.smooth z).endomorphisms.Subsystem E) := by
  have hg : V.genericGroup z ⊆ normalizer U := by
    letI := A.M.pathConnected_points
    obtain ⟨u, _, hm⟩ := (V.group_isGreatest (whole A.X)).1
    let γ := PathConnectedSpace.somePath (A.M.point u) (A.M.point z)
    let B := V.transportedFrame γ
    have he : V.genericGroup z = pointGroup V.weight V.label B.val :=
      (V.genericGroup_eq_transport A.smooth hm γ).trans
        ((V.transportChange γ).pointGroup_eq (fun _ => (columnSpace_mul _ _ _).symm))
    obtain ⟨D⟩ := V.exists_monodromySplit A.smooth z (A.M.fixedPart A.smooth)
    rw [he]
    apply (rational_normalizer hr).pointGroup_subset_of_lie B.property
    intro X hX
    apply lie_normalizer_iff.mpr
    intro Y hY
    have hx : X ∈ lie (V.genericGroup z) := by rw [he]; exact hX
    obtain ⟨T,hT,hc⟩ := D.actions_eq X hx
    have h := (hc _ (hU hY)).eq
    rw [sub_mul,mul_sub] at h
    have heq : X * Y - Y * X = T * Y - Y * T := by
      rw [sub_eq_sub_iff_add_eq_add] at h ⊢
      simpa only [add_comm] using h
    rw [heq]
    exact lie_normalizer_iff.mp (lieSpace_mono (V.rational_algebraicMonodromy z) (rational_normalizer hr) hG hT) _ hY
  exact (V.exists_matrixSubsystem_iff A.smooth z U).mpr ⟨hr,hg,hG⟩

end Variation
end
end ZilberPink.Coordinates
