import ZilberPink.FlatFormVariation
import ZilberPink.IntegralSpan

/-!
# Integral matrix values near a fixed integral matrix
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace FormCorrection

open Matrix
variable {r : ℕ} {A B D Q U X Y : Mat r}

theorem int_eq {a b : ℤ} (h : ‖(a:ℂ)-(b:ℂ)‖ < 1) : a = b := by
  rw [← Int.cast_sub,Complex.norm_intCast,← Int.cast_abs] at h
  have ht : |a-b| < 1 := by exact_mod_cast h
  have he := abs_lt.mp ht
  omega

theorem discrete (ha : FixedSpan.Integral A) :
    ∀ᶠ B in 𝓝 A, FixedSpan.Integral B → B = A := by
  have h (i j : Fin r) : ∀ᶠ B in 𝓝 A, ‖B i j - A i j‖ < 1 := by
    have hc : Continuous (fun B : Mat r => ‖B i j - A i j‖) := by fun_prop
    exact hc.continuousAt.eventually_lt continuousAt_const (by simp)
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr (h i)] with B hh hb
  ext i j
  obtain ⟨a,he⟩ := ha i j
  obtain ⟨b,hf⟩ := hb i j
  rw [← he,← hf,int_eq (a := b) (b := a) (by rw [he,hf];exact hh i j)]

end FormCorrection
end
end ZilberPink.Fuchsian
