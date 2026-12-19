import ZilberPink.JointDiskShift
import ZilberPink.ZKPeriod

/-!
# Quasi-unipotence of an integral isometric horizontal shift

The diagonal bound at points i - n bounds the columns
of the n-th power in the Hodge metric at i.
-/

namespace ZilberPink.Coordinates.WeightEstimate.Shift

open HodgeMinors Matrix NormedSpace Filter Energy.Hermitian PuncturedLine
open scoped Topology Matrix.Norms.Elementwise

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ} {H : ℂ → Mat r}
    {T : RationalChange r} (h : Shift w a Q H T.l)

include h

theorem iterate (m : ℕ) (z : ℂ) (hz : 0 < z.im) : H (z+m) = T.l^m * H z := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_add,Nat.cast_one,← add_assoc,h.shift _ (by simpa using hz),ih,pow_succ',mul_assoc]

theorem isometry_power (m : ℕ) (u v : Vec r) :
    pairing Q ((T.l^m).mulVec u) ((T.l^m).mulVec v) = pairing Q u v := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ',← mulVec_mulVec,← mulVec_mulVec,h.isometry,ih]

private theorem transport_power (hT : T.integral) (m : ℕ) (z : ℂ) (hz : 0 < z.im) (v : Vec r) :
    MetricCompact.quadratic (weilForm w a Q (H (z+m))) ((T.l^m).mulVec v) =
      MetricCompact.quadratic (weilForm w a Q (H z)) v := by
  induction m with
  | zero => simp
  | succ m ih =>
    have ht : 0 < (z+(m:ℂ)).im := by simpa using hz
    have hf (p : ℤ) : T.l.mulVec '' step a (H (z+m)) p = step a (H (z+m+1)) p := by
      rw [h.shift _ ht]
      exact (columnSpace_mul ..).symm
    have he := quadratic_weilForm_transport (e := T) (h.horizontal _ ht).1
      (h.horizontal (z+m+1) (by simpa using hz)).1 ⟨hT,h.isometry,hf⟩ ((T.l^m).mulVec v)
    rw [Nat.cast_add,Nat.cast_one,← add_assoc,pow_succ',← mulVec_mulVec,he,ih]

theorem polynomialGrowth (hT : T.integral) : PolynomialGrowth T.l := by
  obtain ⟨C,n,hC⟩ := halfplane_diagonal h.horizontal
  obtain ⟨ε,he,hb⟩ := MetricCompact.quadratic_lower_bound (weil_posDef (h.horizontal Complex.I (by simp)).1)
  let D := (C:ℝ)*2^n/ε
  intro i j
  refine ⟨1+D,n,fun m => ?_⟩
  let z := Complex.I - (m:ℂ)
  have hz : z.im = 1 := by simp [z]
  have ht := h.transport_power hT m z (by rw [hz];exact zero_lt_one) (Pi.single j 1)
  rw [show z+(m:ℂ) = Complex.I by simp [z],mulVec_single_one] at ht
  have ha := (hb.self_of_nhds ((T.l^m).col j)).trans_eq ht
  simp only [MetricCompact.quadratic,Pi.star_single,star_one,mulVec_single_one,single_one_dotProduct,col_apply] at ha
  have hnorm : 1 + ‖z‖ ≤ 2*(1+(m:ℝ)) := by
    have hh := norm_sub_le Complex.I (m:ℂ)
    simp only [Complex.norm_I,Complex.norm_natCast] at hh
    unfold z
    linarith only [hh,Nat.cast_nonneg (α := ℝ) m]
  have h₁ : ‖(T.l^m).col j‖^2 ≤ D*(1+(m:ℝ))^n := by
    unfold D
    rw [div_mul_eq_mul_div,le_div_iff₀ he,mul_assoc,← mul_pow]
    refine (ha.trans (hC _ hz.ge j)).trans ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hnorm _) (by positivity)
  refine (norm_le_pi_norm ((T.l^m).col j) i).trans ?_
  have h₂ : 1 ≤ (1+(m:ℝ))^n := one_le_pow₀ (le_add_of_nonneg_right (by positivity))
  nlinarith only [h₁,h₂,sq_nonneg (‖(T.l^m).col j‖ - 1)]

theorem exists_logarithm (hT : T.integral) :
    ∃ (m : ℕ) (N : Mat r), 0 < m ∧ IsNilpotent N ∧ exp N = T.l^m ∧
      (∀ A, Commute A T.l → Commute A N) ∧ ∀ σ : ℂ ≃+* ℂ, σ.mapMatrix N = N := by
  choose J hJ using hT.1
  have hu : IsUnit T.l := (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr T.det_left_ne_zero)
  obtain ⟨m,hm,hn⟩ := (h.polynomialGrowth hT).quasiUnipotent hu J (by ext i j;exact hJ i j)
  obtain ⟨N,hN,hE,hc,hs⟩ := exists_nilpotent_log (show IsNilpotent (T.l^m-1) from ⟨r,hn⟩)
  refine ⟨m,N,hm,hN,by simpa using hE,fun A hA => hc A ((hA.pow_right m).sub_right (Commute.one_right A)),?_⟩
  intro σ
  apply hs
  have h' : σ.mapMatrix T.l = T.l := by
    ext i j
    obtain ⟨q,hq⟩ := T.l_rat i j
    change σ (T.l i j) = T.l i j
    rw [← hq,map_ratCast]
  rw [map_sub,map_one,map_pow,h']

end ZilberPink.Coordinates.WeightEstimate.Shift
