import Mathlib.Data.Int.Order.Units
import ZilberPink.Similitude
import ZilberPink.TransportForm
import ZilberPink.WeilTransport

/-!
# Integral similitudes preserving polarized splittings

If a rational similitude sends one splitting to another polarized
by the same form, the Weil forms force its multiplier to be
positive. Integrality in both directions makes it an isometry.
-/

namespace ZilberPink.Coordinates.RationalChange

open scoped ComplexOrder

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {B : Mat r} {Q : Matrix (Fin r) (Fin r) ℚ}
    (e : RationalChange r)

private theorem integral_det {T : Mat r} (h : ∀ i j, ∃ t : ℤ, (t : ℂ) = T i j) :
    ∃ n : ℤ, (n : ℂ) = T.det := by
  choose A hA using h
  let M : Matrix (Fin r) (Fin r) ℤ := A
  have he : M.map (Int.castRingHom ℂ) = T := Matrix.ext hA
  refine ⟨M.det, ?_⟩
  rw [← he]
  exact (Int.castRingHom ℂ).map_det M

theorem det_sq_of_integral (he : e.integral) : e.l.det ^ 2 = 1 := by
  obtain ⟨n, hn⟩ := integral_det he.1
  obtain ⟨m, hm⟩ := integral_det he.2
  have h : n * m = 1 := by
    apply Int.cast_injective (α := ℂ)
    rw [Int.cast_mul, Int.cast_one, hn, hm, ← Matrix.det_mul, e.lv, Matrix.det_one]
  have hu : IsUnit n := isUnit_of_mul_isUnit_left (h.symm ▸ isUnit_one)
  rw [← hn, ← Int.cast_pow, Int.isUnit_sq hu, Int.cast_one]

private theorem positive_multiplier {c v u : ℂ} (hv : 0 < v) (hu : 0 < u) (he : c * v = u) :
    ∃ t : ℝ, 0 < t ∧ c = t := by
  have hv' := Complex.pos_iff.mp hv
  have hu' := Complex.pos_iff.mp hu
  have he₁ : (v.re : ℂ) = v := Complex.ext rfl hv'.2
  have he₂ : (u.re : ℂ) = u := Complex.ext rfl hu'.2
  refine ⟨u.re / v.re, div_pos hu'.1 hv'.1, ?_⟩
  rw [Complex.ofReal_div, he₁, he₂, eq_div_iff hv.ne']
  exact he

theorem isometry_of_integral_similitude (he : e.integral) (hm : e.l ∈ similitudeGroup Q)
    (hB : Polarized w a Q B) (hC : Polarized w a Q (e.l * B)) :
    ∀ v u, pairing Q (e.l.mulVec v) (e.l.mulVec u) = pairing Q v u := by
  apply (pairing_isometry_iff _ _ _).mpr
  by_cases hr : r = 0
  · subst r
    exact Subsingleton.elim _ _
  obtain ⟨_, c, _, hc⟩ := hm
  let P := e⁻¹.pushPairing Q
  have hP : Polarized w a P B := by
    have h := e⁻¹.polarized_pushPairing hC
    rwa [inv_l, ← mul_assoc, e.vl, one_mul] at h
  have hp : P.map (algebraMap ℚ ℂ) = c • Q.map (algebraMap ℚ ℂ) := by
    rw [show P = e.rationalLeft.transpose * Q * e.rationalLeft from rfl,
      Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map, map_rationalLeft, hc]
  have hW : weilForm w a P B = c • weilForm w a Q B := by
    simp only [weilForm, hp, Matrix.transpose_smul, smul_mul_assoc]
  let i : Fin r := ⟨0, Nat.pos_of_ne_zero hr⟩
  have hv : 0 < weilForm w a Q B i i := (weil_posDef hB).diag_pos
  have hu : 0 < weilForm w a P B i i := (weil_posDef hP).diag_pos
  obtain ⟨t, ht, heq⟩ := positive_multiplier hv hu (congrArg (fun A : Mat r => A i i) hW.symm)
  let N := Q.map (algebraMap ℚ ℂ)
  have hN : N.det ≠ 0 := by
    have h : (Q.det : ℂ) = N.det := (algebraMap ℚ ℂ).map_det Q
    rw [← h]
    exact Rat.cast_ne_zero.mpr hB.nondegenerate
  have hd := congrArg Matrix.det hc
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_smul, Fintype.card_fin,
    mul_right_comm, ← pow_two, e.det_sq_of_integral he] at hd
  have hc' : c ^ r = 1 := mul_right_cancel₀ hN hd.symm
  have ht' : t ^ r = 1 := by
    apply Complex.ofReal_injective
    rwa [Complex.ofReal_pow, Complex.ofReal_one, ← heq]
  rw [hc, heq, (pow_eq_one_iff_of_nonneg ht.le hr).mp ht', Complex.ofReal_one, one_smul]

end ZilberPink.Coordinates.RationalChange
