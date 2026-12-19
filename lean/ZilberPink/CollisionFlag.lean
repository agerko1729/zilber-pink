import ZilberPink.CollisionFrame
import ZilberPink.CollisionExtension
import ZilberPink.CollisionAbsorb

/-! # Joint extension of the filtration in a logarithmic frame -/

namespace ZilberPink.Coordinates.HodgeMinors.Relative

open Filter Set Matrix WeightedDisk
open scoped Topology Matrix.Norms.Elementwise

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {r : ℕ}
    {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ} {H U : E → Mat r}
    {g : E → ℂ} {b : E} {n : ℕ}

theorem EndData.extension (h : EndData w a Q H U g b n) :
    ∃ F : E → Mat r, AnalyticAt ℂ F 0 ∧ (F 0).det ≠ 0 ∧
      ∀ᶠ t in 𝓝 0, g t ≠ 0 → (F t).det ≠ 0 ∧ ∀ p, step a (F t) p = step a (U t * H t) p := by
  let l := 𝓝[{t | g t ≠ 0}] (0:E)
  haveI : l.NeBot := frequently_mem_iff_neBot.mp (transverse_nonzero h.axis)
  have hd : ∀ᶠ t in l, (U t * H t).det ≠ 0 := eventually_nhdsWithin_iff.mpr
    (h.regular.mono fun t ht hn => by rw [det_mul];exact mul_ne_zero (ht hn).2.1 (ht hn).1.basis)
  obtain ⟨F,hF,hd,hp⟩ := frame_of_minors (B := fun t => U t * H t) (a := a) nhdsWithin_le_nhds hd (by
    intro p k e he
    obtain ⟨G,hG,hG',hG''⟩ := projective_extension_of_collisions h.axis h.divisor (h.absorbs he) (h.slow he)
      (h.regular.mono fun _ hx hn => ((hx hn).2.2.presented he).analytic_ratio)
    exact ⟨G,hG,hG',eventually_nhdsWithin_iff.mpr hG''⟩)
  exact ⟨F,hF,hd,eventually_nhdsWithin_iff.mp hp⟩

end ZilberPink.Coordinates.HodgeMinors.Relative
