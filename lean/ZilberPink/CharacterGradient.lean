import ZilberPink.CharacterDisk
import ZilberPink.CharacterMarkings

/-!
# The logarithmic gradient on the character covering
-/

/-!
## Simultaneous velocity extension on a parameter sheet
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

open Motion Metric
namespace Family

variable {B : Type*} [TopologicalSpace B] {q : ℕ} {U : Set ℂ}
    {D : Family B q} {π : B → U} (H : D.Branches π)

theorem Branches.extends_disk (hc : IsCoveringMap π) (x : B)
    {T : ℂ → ℂ} (hm : MapsTo T (ball 0 1) U) (hd : DifferentiableOn ℂ T (ball 0 1))
    (ha : T 0 = (π x).val) (h₀ : deriv T 0 ≠ 0) :
    Extends (D.sites x) (fun i => deriv (H.F x i) (π x)) (320000 * limitCost (Fin q) / ‖deriv T 0‖) := by
  letI : Nonempty (Fin q) := ⟨⟨0,H.npos⟩⟩
  obtain ⟨f,hf,hj,hc',he⟩ := H.lift_disk hc x hm hd ha
  have hu := (extends_unit (D.sites x) hf hj hc').scale (deriv T 0)⁻¹
  have hh (i) : (deriv T 0)⁻¹ * deriv (fun t => f t i) 0 = deriv (H.F x i) (π x) := by
    rw [he,ha]
    field_simp
  simpa only [hh,norm_inv,inv_mul_eq_div] using hu

end Family

end
end ZilberPink.Energy.Characters

/-! ## The gradient along a disk -/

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

include H hb hA in
theorem gradient_disk (hc : IsCoveringMap π) (u : (D.system b).Total) {T : ℂ → ℂ}
    (ha : T 0 = A.proj u) (hm : MapsTo T (ball 0 1) U) (hd : DifferentiableOn ℂ T (ball 0 1))
    (h₀ : deriv T 0 ≠ 0) :
    ‖A.diff (Real.log ∘ D.energy b r) u‖ ≤ gradientCost q / ‖deriv T 0‖ := by
  letI : Nonempty (Fin q) := ⟨⟨0,H.npos⟩⟩
  obtain ⟨ρ,hρ,_⟩ := D.positive b r hb u
  let Z := D.reference b A u
  have he := D.local_energy b A hb u ρ hρ
  have hv : (Real.log ∘ D.energy b r) ∘ (A.chart u).lift =ᶠ[𝓝 (A.proj u)]
      fun t => Real.log (wholeEnergy (Z t) ρ) := he.fun_comp Real.log
  rw [PlaneAtlas.diff,hv.fderiv_eq]
  have hn : (wholeValues (Z (A.proj u)) ρ).Nonempty := by
    rw [show Z _ = _ from D.reference_center b A u]
    exact (D.positive b r hb u).nonempty hρ
  have hp : 0 < wholeEnergy (Z (A.proj u)) ρ := by
    have hh := he.eq_of_nhds
    simp only [comp_apply,(A.chart u).recover (A.mem u)] at hh
    exact hh ▸ D.energy_pos b r hb u
  let R := 320000*limitCost (Fin q) / ‖deriv T 0‖
  have hR : 0 ≤ 2*R := by unfold R limitCost cost; positivity
  have hl : 2*(2*R) ≤ gradientCost q / ‖deriv T 0‖ := by
    rw [show 2*(2*R) = 1280000*limitCost (Fin q) / ‖deriv T 0‖ by unfold R; ring]
    exact div_le_div_of_nonneg_right (limitCost_le q) (norm_nonneg _)
  refine (norm_log_derivative_of_motion hn hp hR ?_).trans hl
  intro S hS
  have hu := H.extends_disk hc u.proj hm hd (ha.trans (hA u)) h₀
  let f := fun t i => H.F u.proj i t
  have hf : f (A.proj u) = D.sites u.proj := by rw [hA]; exact funext (H.center D _)
  have hh (i) : HasDerivAt (fun t => f t i) (deriv (H.F u.proj i) (π u.proj)) (A.proj u) := by
    rw [hA]
    exact (H.analytic _ i).differentiableAt.hasDerivAt
  filter_upwards [D.nearby_reference b A H hA u,hu.motions hf hh hS] with t ht ht'
  exact ht.bound (D.base_reference b A u) ht'

end Family

end
end ZilberPink.Energy.Characters
