import ZilberPink.SchottkyMotion
import ZilberPink.SchottkyDisk

/-!
# Secants along a parameter disk

Only the tangent of the disk at its center enters the
velocity scaling. On a punctured disk this gives an
explicit logarithmic factor at every point.
-/

namespace ZilberPink.Energy.Motion

open Function Set Metric

variable {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] (p : ι ↪ ℂ)

theorem consistent_of_parameter_disk {D : Set ℂ} (ho : IsOpen D) {f : ℂ → ι → ℂ}
    (hf : ∀ i, DifferentiableOn ℂ (fun z => f z i) D) (hi : ∀ z ∈ D, Injective (f z))
    {t : ℂ} (hp : ∀ i, f t i = p i)
    {T : ℂ → ℂ} {v : ℂ} (h₀ : T 0 = t) (hm : MapsTo T (ball 0 1) D)
    (hT : DifferentiableOn ℂ T (ball 0 1)) (hd : HasDerivAt T v 0) :
    Consistent p (secant p (fun i => deriv (fun z => f z i) t * v / 320000)) := by
  have hs := consistent_deriv p (f := fun z => f (T z)) (fun i => (hf i).comp hT hm)
    (fun z hz => hi _ (hm hz)) (fun i => by simpa only [h₀] using hp i)
  have he (i : ι) : deriv (fun z => f (T z) i) 0 = deriv (fun z => f z i) t * v := by
    have hh := ((hf i).differentiableAt (ho.mem_nhds (hm (mem_ball_self zero_lt_one)))).hasDerivAt
    exact (hh.comp 0 hd).deriv.trans (by rw [h₀])
  simpa only [he] using hs

theorem consistent_of_punctured_disk {a t : ℂ} {R : ℝ} {f : ℂ → ι → ℂ}
    (hf : ∀ i, DifferentiableOn ℂ (fun z => f z i) (ball a R \ {a}))
    (hi : ∀ z ∈ ball a R \ {a}, Injective (f z))
    (ht : t ∈ ball a R) (hn : t ≠ a) (hp : ∀ i, f t i = p i) :
    Consistent p (secant p (fun i =>
      deriv (fun z => f z i) t * ((t-a) * ↑(2 * Real.log (R / ‖t-a‖))) / 320000)) := by
  obtain ⟨T,h₀,hm,hT,hd⟩ := Schottky.exists_punctured_disk ht hn
  exact consistent_of_parameter_disk p (isOpen_ball.sdiff isClosed_singleton) hf hi hp h₀ hm hT hd

end ZilberPink.Energy.Motion
