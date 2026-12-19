import ZilberPink.AANTransport
import ZilberPink.AACSmooth

/-!
# Holomorphic filtrations in flat complex coordinates

At a plot center, a holomorphic frame in the central fiber
describes the nearby filtration after short parallel transport.
This condition requires no conjugation or polarization on a
second filtered system.
-/

namespace ZilberPink.Coordinates

open Arithmetic Filter Set
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}

def AnalyticSteps (P : ComplexTransport M.Points (Vec r)) (a : Fin r → ℤ)
    (F : M.Points → ℤ → Set (Vec r)) : Prop :=
  ∀ {d : ℕ} (g : Vec d → X), M.Plot g →
    ∃ U ∈ 𝓝 (M.point (g 0)), ∃ B : Vec d → Mat r,
      (∀ i j, AnalyticAt ℂ (fun t => B t i j) 0) ∧
      ∀ᶠ t in 𝓝 0, (B t).det ≠ 0 ∧ ∀ γ : Path (M.point (g 0)) (M.point (g t)), (∀ u, γ u ∈ U) →
        ∀ p, P.along (.mk γ) '' step a (B t) p = F (M.point (g t)) p

namespace Variation

variable (V : Variation M r)

def fiberSteps (x : M.Points) (p : ℤ) := step V.label (V.H (M.value x) (M.value x)) p

theorem analyticSteps : AnalyticSteps V.complexTransport V.label V.fiberSteps := by
  intro d g hg
  let x := g 0
  have hx := V.covers x
  have hh := V.openPatch x x hx
  have ht := hg.eventually_of_near hh
  obtain ⟨B,hB⟩ := V.transversality x d g hg ht
  refine ⟨M.value ⁻¹' V.patch x,(M.eventually_point_iff x _).mpr hh, B,hB.analytic,?_⟩
  filter_upwards [hB.flags,ht] with t hf ht'
  refine ⟨hf.1,fun γ hγ p => ?_⟩
  change (V.transportChange γ).l.mulVec '' step _ _ _ = _
  have he : V.transportChange γ = V.transition (V.covers _) ht' := by
    have h := V.transportChange_in γ hγ hx ht'
    change V.transportChange γ = V.transition (V.covers _) ht' * V.transition hx hx at h
    rwa [transition_self,mul_one] at h
  rw [he,hf.2 p]
  exact V.transition_step (V.covers _) ht' p

end Variation
end ZilberPink.Coordinates
