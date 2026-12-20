import ZilberPink.PeriodFactorParallel
import ZilberPink.HCComposition
import ZilberPink.ComparisonImagesEnd

/-!
# Rational maps between marked Hodge splittings

The conjugation of the point Lie space only needs the intertwining
of the tori. The labels and the polarizations may differ.
-/

namespace ZilberPink.Coordinates.RationalChange

variable {r : ℕ} {w u v : ℤ} {a b c : Fin r → ℤ} {A B C : Mat r} {e f : RationalChange r}

def TorusMatch (e : RationalChange r) (w : ℤ) (a : Fin r → ℤ) (A : Mat r)
    (u : ℤ) (b : Fin r → ℤ) (B : Mat r) : Prop :=
  ∀ t : ℂ, t ≠ 0 → e.l * torusOperator w a A t = torusOperator u b B t * e.l

theorem TorusMatch.inv (h : e.TorusMatch w a A u b B) : e⁻¹.TorusMatch u b B w a A := by
  intro t ht
  have hh := congrArg (fun T : Mat r => e.v * T * e.v) (h t ht)
  dsimp only at hh
  rw [← mul_assoc e.v e.l, e.vl, one_mul, mul_assoc e.v, mul_assoc _ e.l, e.lv, mul_one] at hh
  exact hh.symm

theorem TorusMatch.mul (h : e.TorusMatch u b B v c C) (g : f.TorusMatch w a A u b B) :
    (e*f).TorusMatch w a A v c C := by
  intro t ht
  rw [mul_l,mul_assoc,g t ht,← mul_assoc,h t ht,mul_assoc]

theorem torusMatch_mul (e : RationalChange r) (w : ℤ) (a : Fin r → ℤ) (hA : A.det ≠ 0) :
    e.TorusMatch w a A w a (e.l*A) := by
  intro t _
  have hB : (e.l*A).det ≠ 0 := by rw [Matrix.det_mul]; exact mul_ne_zero e.det_left_ne_zero hA
  rw [← e.act_torusOperator hA hB (fun _ => (columnSpace_mul ..).symm) t]
  change _ = (e.l * torusOperator w a A t * e.v) * e.l
  rw [mul_assoc,e.vl,mul_one]

theorem TorusMatch.map_lie (h : e.TorusMatch w a A u b B) (hw : w = u) (hA : A.det ≠ 0) (hB : B.det ≠ 0) :
    (lieSpace (rational_pointGroup w a A hA)).map (MTQuotient.ofChange e).l =
      lieSpace (rational_pointGroup u b B hB) := by
  subst u
  have hh : (MTQuotient.ofChange e).Compatible w a A b B := h
  exact hh.map_lieSpace hA hB

theorem TorusMatch.finrank_eq (h : e.TorusMatch w a A u b B) (hw : w = u) (hA : A.det ≠ 0) (hB : B.det ≠ 0) :
    Module.finrank ℂ (lieSpace (rational_pointGroup w a A hA)) =
      Module.finrank ℂ (lieSpace (rational_pointGroup u b B hB)) := by
  apply le_antisymm
  · rw [← h.inv.map_lie hw.symm hB hA]
    exact Submodule.finrank_map_le _ _
  rw [← h.map_lie hw hA hB]
  exact Submodule.finrank_map_le _ _

end ZilberPink.Coordinates.RationalChange
