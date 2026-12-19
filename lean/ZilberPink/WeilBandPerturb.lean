import ZilberPink.WeilBandBalance
import ZilberPink.WeilBandSolve

/-! # Solving the two triangular tests in the rescaled algebra -/

namespace ZilberPink.Coordinates.WeilBand

open Filter Matrix SplitLimit
open scoped Topology

variable {r : ℕ} {g : Scale r} {w : ℤ} {a : Fin r → ℤ} {N B : Mat r} {L : Family r}

theorem tendsto_balance (hL : Tendsto L atTop (𝓝 1)) (U : Family r) (X : Mat r) (hu : Tendsto U atTop (𝓝 X)) :
    Tendsto (fun n => balance a B (L n) (U n)) atTop (𝓝 X) := by
  have hf (f : ℤ → ℂ) (M : Family r) (h : Tendsto M atTop (𝓝 1)) :
      Tendsto (fun n => mask a B f ((M n-1)*U n)) atTop (𝓝 0) := by
    have hs := ((maskLinear a B f).continuous_of_finiteDimensional.tendsto _).comp ((h.sub_const 1).mul hu)
    simp only [sub_self,zero_mul,map_zero] at hs
    exact hs
  have hc := (continuous_bar.tendsto _).comp hL
  rw [map_one] at hc
  have he := (hu.add (hf down _ hL)).add (hf up _ hc)
  rw [add_zero,add_zero] at he
  exact he

theorem Graded.perturb (h : Graded g N (grade w a B)) (hB : B.det ≠ 0) (hr : bar N = N)
    (hl : Band g N L) (hL : Tendsto L atTop (𝓝 1)) :
    ∃ U : Family r, Band g N U ∧ Tendsto U atTop (𝓝 1) ∧ ∀ᶠ n in atTop, Triangles a B (L n) (U n) := by
  have hs (U : Family r) (hu : Band g N U) : Band g N (fun n => balance a B (L n) (U n)) := by
    have hf (f : ℤ → ℂ) (M : Family r) (hm : Band g N M) := h.mask hB ((hm.sub (band_one g N)).mul hu) f
    exact (hu.add (hf down _ hl)).add (hf up _ (hl.bar hr))
  obtain ⟨U,hu,he,ht⟩ := solve (tendsto_balance hL) hs
  exact ⟨U,hu,he,ht.mono fun _ hk => triangles_of_eq hB hk⟩

end ZilberPink.Coordinates.WeilBand
