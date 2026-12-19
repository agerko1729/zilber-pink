import ZilberPink.PeriodOrderMoving
import ZilberPink.MRMoving
import ZilberPink.MRTrace
import ZilberPink.AADTrace

/-!
# The loop trace character determines all period dimensions
-/

namespace ZilberPink.Coordinates.Variation

open Function Set Filter
open scoped Topology
noncomputable section

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T]
  {n m r : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel T m}
  {Γ : Subgroup (RationalChange r)}

variable [IrreducibleSpace X] {V : Variation M r} {x z : X}

variable {s : ℕ} {W : Variation M s}

theorem LoopMap.period_le {F : Mat r →ₗ[ℂ] Mat s} (h : V.LoopMap W z F) (hs : M.Smooth)
    (hw : V.weight = W.weight) (Y : Subvariety X) : W.data.p Y ≤ V.data.p Y := by
  obtain ⟨D⟩ := W.exists_monodromySplit_smooth hs z
  rw [← D.moving_period]
  exact (h.moving_representation hw D).period_le hs Y

theorem period_eq_of_common_weight_trace (hs : M.Smooth)
    (he : ∀ γ : Path (M.point z) (M.point z), (V.transportChange γ).l.trace = (W.transportChange γ).l.trace)
    (hw : V.weight = W.weight) : V.data.p = W.data.p := by
  obtain ⟨F,hF⟩ := V.exists_loopMap_of_trace W z hs he
  obtain ⟨G,hG⟩ := W.exists_loopMap_of_trace V z hs (fun γ => (he γ).symm)
  exact funext fun Y => le_antisymm (hG.period_le hs hw.symm Y) (hF.period_le hs hw Y)

/-- No equality of weights is required. Passing to endomorphisms
multiplies the trace on a loop by the trace on its inverse. -/
theorem EqualLoopTraces.period_eq (h : V.EqualLoopTraces W) (hs : M.Smooth) : V.data.p = W.data.p := by
  obtain ⟨z⟩ := (inferInstance : Nonempty X)
  rw [← funext V.endomorphisms_period,← funext W.endomorphisms_period]
  exact period_eq_of_common_weight_trace hs (h.endomorphisms z) rfl

theorem period_eq_of_loop_trace (hs : M.Smooth)
    (he : ∀ γ : Path (M.point z) (M.point z), (V.transportChange γ).l.trace = (W.transportChange γ).l.trace) :
    V.data.p = W.data.p := by
  apply EqualLoopTraces.period_eq _ hs
  letI := M.pathConnected_points
  intro x γ
  let η := PathConnectedSpace.somePath (M.point z) (M.point x)
  simpa only [trace_prefixed] using he ((η.trans γ).trans η.symm)
end
end ZilberPink.Coordinates.Variation
