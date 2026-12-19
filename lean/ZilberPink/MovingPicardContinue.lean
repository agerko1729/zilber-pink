import ZilberPink.MovingPicardRadial

/-!
# All directional equations persist on the full ball
-/

namespace ZilberPink.MovingPicard

open Set Filter Metric
open scoped Topology unitInterval
noncomputable section

open Coordinates

variable {d m : ℕ} {R B : ℝ} {c : Vec d}
    {A : Fin m → Fin m → Vec d × Vec d → ℂ} {f : Vec d → Vec m}

theorem exists_extension (hr : 0 < R) (hb : 0 ≤ B) (hl : (m:ℝ)*B < 1)
    (ha : ∀ i j x, x ∈ ball c R → ∀ v, AnalyticAt ℂ (A i j) (x,v))
    (hs : ∀ i j x, x ∈ ball c R → ∀ v, ‖v‖ < R → ‖A i j (x,v)‖ ≤ B)
    (hf : ∀ᶠ y in 𝓝 c, SolvesAt A f y) :
    ∃ g : Vec d → Vec m, g =ᶠ[𝓝 c] f ∧ ∀ t ∈ ball c R, SolvesAt A g t := by
  obtain ⟨g,he,hg⟩ := exists_radial_extension hr hb hl ha hs hf
  refine ⟨g,he,fun t ht => ⟨hg t ht,fun v i => ?_⟩⟩
  let L := fun x => fderiv ℂ g x v i
  let H := fun x => ∑ j, A i j (x,v) * g x j
  have hL : AnalyticOnNhd ℂ L (ball c R) := fun x hx => analyticAt_pi_iff.mp
    (((ContinuousLinearMap.apply ℂ (Vec m) v).analyticAt _).comp (hg x hx).fderiv) i
  have hH : AnalyticOnNhd ℂ H (ball c R) := by
    intro x hx
    apply Finset.analyticAt_fun_sum
    intro j _
    have ha' : AnalyticAt ℂ (fun x => A i j (x,v)) x :=
      (ha i j x hx v).comp_of_eq (analyticAt_id.prod analyticAt_const) rfl
    exact ha'.mul (analyticAt_pi_iff.mp (hg x hx) j)
  have hh : L =ᶠ[𝓝 c] H := by
    filter_upwards [he.eventuallyEq_nhds,hf] with x he hf
    unfold L H
    rw [he.fderiv_eq,he.self_of_nhds]
    exact hf.2 _ _
  exact hL.eqOn_of_preconnected_of_eventuallyEq hH (convex_ball _ _).isPreconnected (mem_ball_self hr) hh ht

end
end ZilberPink.MovingPicard
