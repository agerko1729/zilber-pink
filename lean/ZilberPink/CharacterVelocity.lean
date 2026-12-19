import ZilberPink.CharacterDisk

/-!
# Simultaneous velocity extension on a parameter sheet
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
