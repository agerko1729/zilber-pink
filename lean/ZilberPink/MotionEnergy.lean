import ZilberPink.MotionLift
import ZilberPink.MotionMarking

/-!
# An energy gradient bound independent of the locations of moving punctures
-/

namespace ZilberPink.Energy.Motion

open Function Set Filter
open scoped Topology
noncomputable section

open Metric Cut Hermitian

variable {Y : Type*} [TopologicalSpace Y] {U : Set ℂ} (D : Punctures U Y)
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (p : ι ↪ ℂ) (q : ι → Y) {a : ℂ}
    (hq : ∀ i, (D.proj (q i)).val = a) (hp : ∀ i, D.site (q i) = p i)
    {T : ℂ → ℂ} (hm : MapsTo T (ball 0 1) U) (hd : DifferentiableOn ℂ T (ball 0 1))
    (ha : T 0 = a) (h₀ : deriv T 0 ≠ 0)

include hq hp hm hd ha h₀

theorem Punctures.extends_disk :
    Extends p (fun i => deriv (D.branch (q i)) a) (320000 * limitCost ι / ‖deriv T 0‖) := by
  have hi : Injective q := fun i j h => p.injective ((hp i).symm.trans ((congrArg _ h).trans (hp j)))
  obtain ⟨f,hf,hj,hc,he⟩ := D.lift_disk q hm hd (fun i => (hq i).trans ha.symm) hi
  have hu := (extends_unit p hf hj (fun i => (hc i).trans (hp i))).scale (deriv T 0)⁻¹
  have hh (i) : (deriv T 0)⁻¹ * deriv (fun t => f t i) 0 = deriv (D.branch (q i)) a := by
    rw [he,ha]
    field_simp
  simpa only [hh,norm_inv,inv_mul_eq_div] using hu

variable {F : Type*} {Ω : ℂ → Type*} [∀ t, TopologicalSpace (Ω t)] {Z : ∀ t, FlatCover F (Ω t)}
    (hb : (Z a).base = (range p)ᶜ)
    (hmark : ∀ᶠ t in 𝓝 a, Nearby (Z a) (Z t) p (fun i => D.branch (q i) t))

include hb hmark

theorem Punctures.marked_disk {R : ℝ} (hR : 2*(320000*limitCost ι / ‖deriv T 0‖) < R) :
    ∀ᶠ t in 𝓝 a, ∃ φ : MarkedMotion (Z a) (Z t), φ.forward.BeltramiBound (R*dist t a) := by
  have he := D.extends_disk p q hq hp hm hd ha h₀
  let f := fun t i => D.branch (q i) t
  have hc : f a = p := by
    funext i
    have hi := (D.germ (q i)).eq_of_nhds
    rw [hp,hq] at hi
    exact hi.symm
  have hh (i) : HasDerivAt (fun t => f t i) (deriv (D.branch (q i)) a) a := by
    rw [← hq i]
    exact (D.diff (q i)).hasDerivAt
  filter_upwards [hmark,he.motions hc hh hR] with t h h'
  exact h.bound hb h'

theorem Punctures.log_energy_disk [Group F] {r : ℕ} {σ : F →* Mat r}
    (he : (wholeValues (Z a) σ).Nonempty) (hpos : 0 < wholeEnergy (Z a) σ) :
    ‖fderiv ℝ (fun t => Real.log (wholeEnergy (Z t) σ)) a‖ ≤ 1280000*limitCost ι / ‖deriv T 0‖ := by
  have hk : 0 ≤ 2*(320000*limitCost ι / ‖deriv T 0‖) := by unfold limitCost cost; positivity
  exact (norm_log_derivative_of_motion he hpos hk
    (fun _ hR => D.marked_disk p q hq hp hm hd ha h₀ hb hmark hR)).trans_eq (by ring)

end
end ZilberPink.Energy.Motion
