import ZilberPink.CharacterBranches
import ZilberPink.MotionUniform

/-!
# Local Lipschitz regularity on the character covering
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

open Hermitian Cut PathCover Motion Metric MeasureTheory
namespace Family

variable {B : Type} [TopologicalSpace B] [LocPathConnectedSpace B] {q r : ℕ} {U : Set ℂ}
    (D : Family B q) {π : B → U} (H : D.Branches π) (b : (D.sheets ℤ).Total)
    (hb : Positive (D.X b.proj) r b.label) (A : PlaneAtlas (D.system b).Total)
    (hA : ∀ u, A.proj u = (π u.proj).val)

theorem base_reference (u : (D.system b).Total) :
    (D.reference b A u (A.proj u)).base = (range (D.sites u.proj))ᶜ := by
  rw [D.reference_center,D.cover]
  rfl

include hb hA H in
theorem regular_energy : A.Regular (D.energy b r) := by
  let rep := fun u => (D.positive b r hb u).choose
  have hr (u) : Realizes u.label.val (rep u) := (D.positive b r hb u).choose_spec.1
  have he (u) := D.local_energy b A hb u _ (hr u)
  have hn (u) : (wholeValues (D.reference b A u (A.proj u)) (rep u)).Nonempty := by
    rw [D.reference_center]
    exact (D.positive b r hb u).nonempty (hr u)
  refine PlaneAtlas.regular_of_local_motions he hn fun u => ?_
  let p := D.sites u.proj
  obtain ⟨M⟩ := exists_motionBumps p.injective
  let f := fun t i => H.F u.proj i t
  have h₀ : f (A.proj u) = p := by rw [hA]; exact funext (H.center D _)
  have hf : ContDiffAt ℝ 2 f (A.proj u) := by
    rw [hA]
    exact contDiffAt_pi.mpr fun i => (H.analytic _ i).contDiffAt.restrict_scalars ℝ
  refine ⟨fun t => M.motion (f t),M.disks,M.compact_disks,fun z _ => ?_,
    .of_forall fun t _ hz => M.outside _ hz,(congrArg M.motion h₀).trans M.at_center,
    nearby_bumps M h₀ hf.continuousAt (D.base_reference b A u) (D.nearby_reference b A H hA u)⟩
  have hh := ContDiffAt.comp (f := Prod.fst) (A.proj u,z) hf contDiffAt_fst
  exact M.smooth.contDiffAt.comp (A.proj u,z) (hh.prodMk contDiffAt_snd)

end Family

end
end ZilberPink.Energy.Characters
