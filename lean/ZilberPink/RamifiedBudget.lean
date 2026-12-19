import ZilberPink.RamifiedDatum
import ZilberPink.LocalPacketTuple
import ZilberPink.LineApproxLift

/-!
# Absorbing a subpower cost on the inverse sheet
-/

namespace ZilberPink.Precision.LineApprox.LocalPacket.Plane

open Polynomial
noncomputable section
open scoped NumberField

private theorem rescale {T : Datum} {z : ℂ} {H K : ℝ} (h : T.Simultaneous z H K) {H' K' B : ℝ}
    (hH : 0 ≤ H') (hB : 0 ≤ B) (hh : H' ≤ B*H) (hk : B*K ≤ K') : T.Simultaneous z H' K' := by
  obtain ⟨m,L,hm,hs,hb,_⟩ := h
  refine ⟨m,L,hm,hs,?_,hH⟩
  calc
    _ ≤ (Module.finrank ℚ T.E:ℝ)*m*(B*H) := mul_le_mul_of_nonneg_left hh (by positivity)
    _ = B*((Module.finrank ℚ T.E:ℝ)*m*H) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hb hB).trans hk

theorem lift_budget {T : Datum} {k u δ : ℝ} {c d b : ℕ} {z : ℂ} (hk : 0 < k) (hu : 1 ≤ u) (he : 0 < δ)
    (hc : (1+(c:ℝ))^2 ≤ k^(δ/2)) (hb : (d:ℝ)*(b+u^δ) ≤ k^(1-δ))
    (hs : T.Simultaneous z (b+u^δ) (k^(1-δ))) :
    ((d*c:ℕ):ℝ)*((c*(1+b):ℕ)+u^(δ/2)) ≤ k^(1-δ/2) ∧
      T.Simultaneous z ((c*(1+b):ℕ)+u^(δ/2)) (k^(1-δ/2)) := by
  have hB : (c*(1+b):ℕ)+u^(δ/2) ≤ (1+(c:ℝ))*((b:ℝ)+u^δ) := by
    push_cast
    linarith [Real.rpow_le_rpow_of_exponent_le hu (show δ/2 ≤ δ by linarith),
      mul_le_mul_of_nonneg_left (Real.one_le_rpow hu he.le) (Nat.cast_nonneg (α:=ℝ) c),Nat.cast_nonneg (α:=ℝ) b]
  have hK : (1+(c:ℝ))^2 * k^(1-δ) ≤ k^(1-δ/2) := calc
    _ ≤ k^(δ/2)*k^(1-δ) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by rw [← Real.rpow_add hk]; congr 1; ring
  refine ⟨?_,rescale hs (by positivity) (by positivity) hB ((mul_le_mul_of_nonneg_right ?_ (by positivity)).trans hK)⟩
  · calc
      _ ≤ ((d:ℝ)*(1+c))*((1+(c:ℝ))*(b+u^δ)) := by
        refine mul_le_mul ?_ hB (by positivity) (by positivity)
        push_cast
        linarith
      _ = (1+(c:ℝ))^2*((d:ℝ)*(b+u^δ)) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hb (by positivity)).trans hK
  · nlinarith only [Nat.cast_nonneg (α:=ℝ) c,sq_nonneg (c:ℝ)]

end
end ZilberPink.Precision.LineApprox.LocalPacket.Plane
