import ZilberPink.WeilHarmonicLower
import ZilberPink.HodgeGrading
import ZilberPink.WeilTransport

/-!
# Grading as a primitive of the holomorphic metric speed

The grading drops by two on a horizontal tangent. The Weil
operator changes sign between the same two adjacent pieces.
-/

namespace ZilberPink.Coordinates.WeilHarmonic

open Matrix Filter Set Function Energy.Dirichlet PuncturedLine SplitAnalytic
open scoped Matrix.Norms.Frobenius Topology ComplexOrder

noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ} {B : ℂ → Mat r} {x : ℂ}

def phase (w p : ℤ) : ℂ := Complex.I ^ p * (star Complex.I) ^ (w-p)

theorem phase_eq (w p : ℤ) : phase w p = Complex.I^(2*p-w) := by
  have hi : star Complex.I = Complex.I⁻¹ := by simp
  rw [phase,hi,_root_.inv_zpow,← _root_.zpow_neg,← zpow_add₀ Complex.I_ne_zero,show p + -(w-p) = 2*p-w by omega]

theorem phase_pred (w p : ℤ) : phase w p = -phase w (p-1) := by
  rw [phase_eq,phase_eq,show 2*p-w = 2*(p-1)-w + 2 by omega,zpow_add₀ Complex.I_ne_zero]
  rw [show Complex.I ^ (2 : ℤ) = -1 by exact Complex.I_sq,mul_neg_one]

def grading (w : ℤ) (a : Fin r → ℤ) (B : ℂ → Mat r) (z : ℂ) := grade w a (B z)

def operator (w : ℤ) (a : Fin r → ℤ) (B : ℂ → Mat r) (z : ℂ) := torusOperator w a (B z) Complex.I

def metric (w : ℤ) (a : Fin r → ℤ) (Q : Matrix (Fin r) (Fin r) ℚ) (B : ℂ → Mat r) (z : ℂ) :=
  weilForm w a Q (B z)

theorem matrix_eq_of_piece {H S T : Mat r} (hb : H.det ≠ 0)
    (he : ∀ p v, v ∈ piece a H p → S.mulVec v = T.mulVec v) : S = T := by
  have hh : S*H = T*H := by
    ext i j
    exact congrFun (he _ _ (column_in_piece a H j)) i
  simpa only [mul_assoc,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hb),mul_one] using
    congrArg (· * H⁻¹) hh

variable (h : ∀ᶠ z in 𝓝 x, HorizontalAt w a Q B z)
include h

theorem smooth_grade : Smooth (grading w a B) x := smooth_op h (fun p => ((2*p-w : ℤ):ℂ))

theorem smooth_operator : Smooth (operator w a B) x := smooth_op h (phase w)

theorem germ : MetricGerm (metric w a Q B) x :=
  MetricGerm.of_smooth ((Smooth.const ((Q.map (algebraMap ℚ ℂ)).transpose)).mul (smooth_operator h))
    (h.mono fun _ hz => weil_posDef hz.1)

theorem W_operator : W hol (operator w a B) x = -(operator w a B x * W hol (grading w a B) x) := by
  have hb := h.self_of_nhds.1
  apply matrix_eq_of_piece (a := a) hb.basis
  intro p v hv
  obtain ⟨u,hu,he⟩ := exists_lower h hv
  have hw : (W hol (operator w a B) x).mulVec v = (phase w p - phase w (p-1)) • u := he (phase w)
  have hg : (W hol (grading w a B) x).mulVec v = (2:ℂ) • u := by
    have hh := he (fun q => ((2*q-w : ℤ) : ℂ))
    change _ = (((2*p-w:ℤ):ℂ) - ((2*(p-1)-w:ℤ):ℂ)) • u at hh
    rw [← Int.cast_sub,show 2*p-w-(2*(p-1)-w) = 2 by omega,Int.cast_ofNat] at hh
    exact hh
  rw [hw,neg_mulVec,← mulVec_mulVec,hg,mulVec_smul,operator,weil_piece hb hu,← phase_eq,
    smul_smul,← neg_smul,phase_pred w p]
  congr 1
  ring

theorem speed_grade : Energy.Dirichlet.speed (metric w a Q B) hol x = -W hol (grading w a B) x := by
  let D : Mat r := ((Q.map (algebraMap ℚ ℂ)).transpose)
  have hw : W hol (metric w a Q B) x = -(metric w a Q B x * W hol (grading w a B) x) := by
    change W hol ((fun _ => D) * operator w a B) x = -(D * operator w a B x * _)
    rw [W_mul hol (Smooth.const D) (smooth_operator h),W_const,zero_mul,zero_add,W_operator h,mul_neg,mul_assoc]
  change (metric w a Q B x)⁻¹ * W hol (metric w a Q B) x = _
  rw [hw,mul_neg,← mul_assoc,nonsing_inv_mul _ (germ h).unit,one_mul]

end
end ZilberPink.Coordinates.WeilHarmonic
