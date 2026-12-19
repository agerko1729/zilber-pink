import ZilberPink.ArcResolutionInput
import ZilberPink.DivisorGeometryDescent
import ZilberPink.GenericRemovable

/-!
# Extending a convergent holomorphic map through coordinate walls
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open ComplexGerms Module
variable {n k : ℕ} {x : Vec n} {S : Set (Vec n)}

namespace ArcResolution

theorem generic_le_torus : generic (0 : Vec k) ≤ 𝓝[torus k] 0 :=
  le_inf generic_le_nhds (le_principal_iff.mpr (mem_of_superset PuncturedCube.generic_region (fun _ h i => (h i).1)))

theorem removable_torus {g : Vec k → Vec n} (ht : Tendsto g (𝓝[torus k] 0) (𝓝 x))
    (ha : ∀ᶠ t in 𝓝[torus k] 0, AnalyticAt ℂ g t) :
    ∃ f : Vec k → Vec n, AnalyticAt ℂ f 0 ∧ f 0 = x ∧ g =ᶠ[𝓝[torus k] 0] f := by
  have hc (i : Fin n) : ∃ f, AnalyticAt ℂ f 0 ∧ (fun y => g y i) =ᶠ[generic 0] f := by
    have h := ((continuous_apply i).tendsto x).comp (ht.mono_left generic_le_torus)
    apply removable_of_generic_bound ((ha.filter_mono generic_le_torus).mono fun _ hy =>
      analyticAt_pi_iff.mp hy i)
    exact ((h.norm).eventually (gt_mem_nhds (lt_add_one ‖x i‖))).mono fun _ hy => hy.le
  choose f hf he using hc
  let F := fun t i => f i t
  have hF : AnalyticAt ℂ F 0 := analyticAt_pi_iff.mpr hf
  have hh : g =ᶠ[generic 0] F := (eventually_all.mpr he).mono fun _ hy => funext hy
  refine ⟨F,hF,tendsto_nhds_unique (hF.continuousAt.tendsto.mono_left generic_le_nhds)
    ((ht.mono_left generic_le_torus).congr' hh),?_⟩
  filter_upwards [ha,nhdsWithin_le_nhds (eventually_generic_near hh),
    nhdsWithin_le_nhds hF.eventually_analyticAt] with t ht he hf
  exact tendsto_nhds_unique ((ht.continuousAt.tendsto.mono_left generic_le_nhds).congr' he)
    (hf.continuousAt.tendsto.mono_left generic_le_nhds)

end ArcResolution
end
end ZilberPink.Coordinates
