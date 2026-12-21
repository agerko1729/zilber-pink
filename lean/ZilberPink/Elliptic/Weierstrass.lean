import Mathlib.Analysis.SpecialFunctions.Log.PosLog
import Mathlib.Topology.MetricSpace.HausdorffDistance
import ZilberPink.Elliptic.Height
import ZilberPink.SchneiderCurve
import ZilberPink.SchneiderDenominator
import ZilberPink.SchneiderInvariants
import ZilberPink.SchneiderPole

/-!
# Uniform control of the Weierstrass function near its poles

Translate the argument to a nearest lattice representative. Each
noncentral term is bounded by a multiple of the distance to the
lattice times a reciprocal cube. Comparison with the square lattice
makes the resulting error estimate uniform, including at the cusp.
-/

namespace ZilberPink.Schneider

open Metric
noncomputable section

private theorem square_bound {τ : ℂ} (hr : |τ.re| ≤ 1) (hi : 1/2 ≤ τ.im) (m n : ℤ) :
    ‖(m:ℂ) + (n:ℂ)*Complex.I‖ ≤ 5 * ‖(m:ℂ) + (n:ℂ)*τ‖ := by
  let z := (m:ℂ) + (n:ℂ)*τ
  have hn : |(n:ℝ)| ≤ 2 * ‖z‖ := by
    have h := Complex.abs_im_le_norm z
    rw [show z.im = (n:ℝ)*τ.im by simp [z], abs_mul, abs_of_nonneg (show 0 ≤ τ.im by linarith)] at h
    linarith [mul_le_mul_of_nonneg_left hi (abs_nonneg (n:ℝ))]
  have hm : |(m:ℝ)| ≤ ‖z‖ + |(n:ℝ)| := by
    rw [show (m:ℝ) = z.re - (n:ℝ)*τ.re by simp [z]]
    refine (abs_sub _ _).trans (add_le_add (Complex.abs_re_le_norm z) ?_)
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) hr
  have h := Complex.norm_le_abs_re_add_abs_im ((m:ℂ) + (n:ℂ)*Complex.I)
  rw [show ((m:ℂ) + (n:ℂ)*Complex.I).re = (m:ℝ) by simp,
      show ((m:ℂ) + (n:ℂ)*Complex.I).im = (n:ℝ) by simp] at h
  change _ ≤ 5 * ‖z‖
  linarith

private theorem summable_cubes (L : PeriodPair) :
    Summable (fun t : L.lattice => (‖(t:ℂ)‖^3)⁻¹) := by
  have h := ZLattice.summable_norm_rpow L.lattice (-3) (by simp; norm_num)
  change Summable (fun t : L.lattice => ‖(t:ℂ)‖^(-3:ℝ)) at h
  simpa only [Real.rpow_neg (norm_nonneg _), Real.rpow_ofNat] using h

private theorem cube_bound (L K : PeriodPair) (h₁ : L.ω₁ = 1) (hr : |L.ω₂.re| ≤ 1) (hi : 1/2 ≤ L.ω₂.im)
    (hk₁ : K.ω₁ = 1) (hk₂ : K.ω₂ = Complex.I) (t : L.lattice) :
    (‖(t:ℂ)‖^3)⁻¹ ≤ 125 * (‖(K.latticeEquivProd.symm (L.latticeEquivProd t):ℂ)‖^3)⁻¹ := by
  let e := L.latticeEquivProd.trans K.latticeEquivProd.symm
  change _ ≤ 125 * (‖(e t:ℂ)‖^3)⁻¹
  by_cases ht : t = 0
  · simp [ht]
  have he : 0 < ‖(e t:ℂ)‖ := norm_pos_iff.mpr (by
    intro h
    exact ht (e.injective (by rw [map_zero]; exact Subtype.ext h)))
  have hb : ‖(e t:ℂ)‖ ≤ 5 * ‖(t:ℂ)‖ := by
    obtain ⟨⟨m,n⟩,rfl⟩ := L.latticeEquivProd.symm.surjective t
    simp only [e, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, PeriodPair.latticeEquiv_symm_apply,
      h₁,hk₁,hk₂,mul_one]
    exact square_bound hr hi m n
  have hl : 0 < ‖(t:ℂ)‖ := by linarith
  rw [← one_div,← div_eq_mul_inv,div_le_div_iff₀ (pow_pos hl _) (pow_pos he _),one_mul]
  calc
    _ ≤ (5 * ‖(t:ℂ)‖)^3 := pow_le_pow_left₀ he.le hb _
    _ = _ := by ring

theorem uniform_reciprocal_cubes :
    ∃ M : ℝ, 0 < M ∧ ∀ L : PeriodPair, L.ω₁ = 1 → |L.ω₂.re| ≤ 1 → 1/2 ≤ L.ω₂.im →
      (∑' t : L.lattice, (‖(t:ℂ)‖^3)⁻¹) ≤ M := by
  obtain ⟨K,hk₁,hk₂⟩ : ∃ K : PeriodPair, K.ω₁ = 1 ∧ K.ω₂ = Complex.I :=
    ⟨normalizedPair ⟨Complex.I,by simp⟩,rfl,rfl⟩
  let M := ∑' t : K.lattice, (‖(t:ℂ)‖^3)⁻¹
  have hm : 0 ≤ M := tsum_nonneg fun _ => by positivity
  refine ⟨1 + 125*M,by positivity,?_⟩
  intro L h₁ hr hi
  let e := L.latticeEquivProd.toEquiv.trans K.latticeEquivProd.symm.toEquiv
  let f := fun t : K.lattice => (‖(t:ℂ)‖^3)⁻¹
  have hs : HasSum (f ∘ e) M := (e.hasSum_iff (f:=f)).mpr (summable_cubes K).hasSum
  refine (hasSum_le ?_ (summable_cubes L).hasSum (hs.mul_left 125)).trans
    (le_add_of_nonneg_left zero_le_one)
  intro t
  exact cube_bound L K h₁ hr hi hk₁ hk₂ t

private theorem summand_bound {z t : ℂ} (ht : t ≠ 0) (h : ‖z‖ ≤ ‖z-t‖) :
    ‖1/(z-t)^2 - 1/t^2‖ ≤ 6 * ‖z‖ * (‖t‖^3)⁻¹ := by
  have hl : ‖t‖ ≤ 2 * ‖z-t‖ := by
    have h₁ := norm_sub_norm_le t z
    rw [norm_sub_rev] at h₁
    linarith
  have hp := norm_pos_iff.mpr ht
  have hd : 0 < ‖z-t‖ := by linarith
  have hu : ‖(z-t)⁻¹‖ ≤ 2 * ‖t‖⁻¹ := by
    rw [norm_inv, ← one_div, ← div_eq_mul_inv,div_le_div_iff₀ hd hp,one_mul]
    exact hl
  have hv : ‖(z-t)⁻¹ - t⁻¹‖ ≤ 3 * ‖t‖⁻¹ := by
    have hh := norm_sub_le (z-t)⁻¹ t⁻¹
    rw [norm_inv t] at hh
    linarith
  have he : 1/(z-t)^2 - 1/t^2 = z * t⁻¹ * (z-t)⁻¹ * ((z-t)⁻¹ - t⁻¹) := by
    field_simp [ht,norm_pos_iff.mp hd]
    ring
  rw [he,norm_mul,norm_mul,norm_mul,norm_inv t]
  calc
    _ ≤ ‖z‖ * ‖t‖⁻¹ * (2 * ‖t‖⁻¹) * (3 * ‖t‖⁻¹) := by gcongr
    _ = _ := by rw [←inv_pow]; ring

/-- Uniform error relative to the nearest principal part, after translation. -/
theorem uniform_weierstrass_nearest :
    ∃ C : ℝ, 0 < C ∧ ∀ L : PeriodPair, L.ω₁ = 1 → |L.ω₂.re| ≤ 1 → 1/2 ≤ L.ω₂.im →
      ∀ z : ℂ, (∀ t ∈ L.lattice, ‖z‖ ≤ ‖z-t‖) → ‖L.weierstrassP z - 1/z^2‖ ≤ C * ‖z‖ := by
  obtain ⟨M,hM,h⟩ := uniform_reciprocal_cubes
  refine ⟨6*M,by positivity,?_⟩
  intro L h₁ hr hi z hz
  have he : L.weierstrassPExcept 0 z = L.weierstrassP z - 1/z^2 := by
    simpa [sub_eq_add_neg] using L.weierstrassPExcept_def 0 z
  rw [←he,mul_right_comm 6 M]
  refine le_trans ((L.hasSum_weierstrassPExcept 0 z).norm_le_of_bounded
    ((summable_cubes L).hasSum.mul_left (6*‖z‖)) ?_)
    (mul_le_mul_of_nonneg_left (h L h₁ hr hi) (by positivity))
  intro t
  split_ifs with ht
  · rw [norm_zero]; positivity
  exact summand_bound ht (hz t t.property)

/-- Two-sided bound in terms of the distance to the entire lattice.
At a lattice point both terms are zero by Mathlib's conventions.
The estimate for the meromorphic function applies off the lattice. -/
theorem uniform_weierstrass :
    ∃ C : ℝ, 0 < C ∧ ∀ L : PeriodPair, L.ω₁ = 1 → |L.ω₂.re| ≤ 1 → 1/2 ≤ L.ω₂.im →
      ∀ z : ℂ, |‖L.weierstrassP z‖ - (infDist z L.lattice ^ 2)⁻¹| ≤ C * infDist z L.lattice := by
  obtain ⟨C,hc,h⟩ := uniform_weierstrass_nearest
  refine ⟨C,hc,?_⟩
  intro L h₁ hr hi z
  obtain ⟨u,hu,he⟩ := L.isClosed_lattice.exists_infDist_eq_dist ⟨0,L.lattice.zero_mem⟩ z
  rw [dist_eq_norm] at he
  have ht (t : ℂ) (ht : t ∈ L.lattice) : ‖z-u‖ ≤ ‖z-u-t‖ := by
    rw [←he,sub_sub,←dist_eq_norm]
    exact infDist_le_dist_of_mem (L.lattice.add_mem hu ht)
  have hh := (abs_norm_sub_norm_le (L.weierstrassP (z-u)) (1/(z-u)^2)).trans
    (h L h₁ hr hi (z-u) ht)
  have hp : L.weierstrassP (z-u) = L.weierstrassP z := L.weierstrassP_sub_coe z ⟨u,hu⟩
  rwa [hp,one_div,norm_inv,norm_pow,←he] at hh

/-- For a scale bounded below, any regular argument where the scaled
coordinate has magnitude at most three stays uniformly away from the poles. -/
theorem uniform_center_clearance (c : ℝ) (hc : 0 < c) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ D : Curve, |D.tau.re| ≤ 1 → 1/2 ≤ D.tau.im → c ≤ ‖D.w‖ →
      ∀ z ∉ D.L.lattice, ‖D.xFn z‖ ≤ 3 → ε ≤ infDist z D.L.lattice := by
  obtain ⟨C,hC,h⟩ := uniform_weierstrass
  let b := 3 / c^2
  have hb : 0 < b := by unfold b;positivity
  have hk : 0 < 1+C+b := by positivity
  refine ⟨(1+C+b)⁻¹,by positivity,?_⟩
  intro D hr hi hw z hz hX
  let d := infDist z D.L.lattice
  have hd : 0 < d := (D.L.isClosed_lattice.notMem_iff_infDist_pos ⟨0,D.L.lattice.zero_mem⟩).mp hz
  have hP : ‖D.L.weierstrassP z‖ ≤ b := by
    rw [Curve.xFn,norm_mul,norm_pow] at hX
    apply (le_div_iff₀ (pow_pos hc _)).mpr
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc.le hw _) (norm_nonneg _)).trans hX
  change (1+C+b)⁻¹ ≤ d
  by_cases h₁ : 1 ≤ d
  · exact ((inv_le_one₀ hk).mpr (by linarith)).trans h₁
  have hh : -(C*d) ≤ ‖D.L.weierstrassP z‖ - (d^2)⁻¹ := (abs_le.mp (h D.L D.first hr hi z)).1
  have hp : d⁻¹ ≤ (d^2)⁻¹ := by
    apply inv_anti₀ (by positivity)
    nlinarith
  have he := mul_le_of_le_one_right hC.le (le_of_not_ge h₁)
  have hl : d⁻¹ ≤ 1+C+b := by linarith
  simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hd) hl

end
end ZilberPink.Schneider

/-!
## Bounded regular centers and discriminant normalization

A bounded integral value of the elliptic coordinate gives an algebraic
regular center. In the reduced region the normalized scale is bounded
below, so these centers stay uniformly away from the poles.
-/

namespace ZilberPink.Schneider

open Filter Set Metric Legendre Legendre.CM
open scoped Topology
noncomputable section

namespace Curve

variable (D : Curve)

private theorem small_representative (z : ℂ) :
    ∃ t ∈ D.L.lattice, ‖z-t‖ ≤ 1 + ‖D.tau‖ := by
  let y := z.im / D.tau.im
  let x := z.re - y*D.tau.re
  have hz : z = (x:ℂ) + (y:ℂ)*D.tau := by
    apply Complex.ext
    · simp [x]
    have ht : D.tau.im ≠ 0 := D.positive.ne'
    simp [y,ht]
  have hb (v : ℝ) : ‖(v:ℂ) - (⌊v⌋:ℤ)‖ ≤ 1 := by
    rw [show (v:ℂ) - (⌊v⌋:ℤ) = (Int.fract v : ℝ) by simp [Int.fract,-Int.self_sub_floor],
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Int.fract_nonneg v)]
    exact (Int.fract_lt_one v).le
  let t := (⌊x⌋:ℂ) + (⌊y⌋:ℂ)*D.tau
  refine ⟨t,PeriodPair.mem_lattice.mpr ⟨⌊x⌋,⌊y⌋,by simp [D.first,t,tau]⟩,?_⟩
  rw [show z-t = ((x:ℂ) - (⌊x⌋:ℂ)) + ((y:ℂ) - (⌊y⌋:ℂ))*D.tau by rw [hz]; unfold t; ring]
  refine (norm_add_le _ _).trans (add_le_add (hb x) ?_)
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hb y)

/-- Both elliptic coordinates of a center are algebraic and the second is nonzero. -/
theorem exists_small_center :
    ∃ u : D.Center, D.xFn u.z ∈ ({0,1,2,3} : Set ℂ) ∧ ‖u.z‖ ≤ 1 + ‖D.tau‖ := by
  obtain ⟨n,hn,he⟩ : ∃ n : ℕ, n ≤ 3 ∧ D.cubic.eval (n:ℂ) ≠ 0 := by
    by_contra! h
    have h₀ := h 0 (by decide)
    have h₁ := h 1 (by decide)
    have h₂ := h 2 (by decide)
    simp only [cubic,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,
      Polynomial.eval_pow,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] at h₀ h₁ h₂
    have hh : (24:ℂ) = 0 := by linear_combination h₀ + h₂ - 2*h₁
    norm_num at hh
  obtain ⟨z,hz,hx⟩ := D.surjective n
  obtain ⟨t,ht,hs⟩ := D.small_representative z
  have hu : z-t ∉ D.L.lattice := by
    intro h
    exact hz (by simpa using D.L.lattice.add_mem h ht)
  have hX : D.xFn (z-t) = n := by rw [sub_eq_add_neg,D.x_add z (D.L.lattice.neg_mem ht),hx]
  have hY := D.cubic_eval hu
  rw [hX] at hY
  have ha : IsAlgebraic ℚ (D.xFn (z-t)) := hX.symm ▸ isAlgebraic_nat n
  have hb : IsAlgebraic ℚ (D.yFn (z-t)) := by
    apply IsAlgebraic.of_pow (n:=2) (by decide)
    rw [hY]
    simp only [cubic,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,Polynomial.eval_pow]
    have hc : IsAlgebraic ℚ (n:ℂ) := isAlgebraic_nat n
    exact (((show IsAlgebraic ℚ (4:ℂ) from isAlgebraic_nat 4).mul (hc.pow 3)).sub
      (D.algebraic₂.mul hc)).sub D.algebraic₃
  refine ⟨⟨z-t,hu,?_,ha,hb⟩,?_,hs⟩
  · intro hy
    rw [hy,zero_pow two_ne_zero] at hY
    exact he hY.symm
  change D.xFn (z-t) ∈ ({0,1,2,3} : Set ℂ)
  rw [hX]
  interval_cases n <;> simp

end Curve

private theorem discriminant_bounds :
    ∃ A : ℝ, 0 < A ∧ ∀ z : ℂ, 1/2 ≤ z.im →
      ‖Node.disc z‖ ≤ A ∧ ‖Node.disc z‖⁻¹ ≤ A * (1 + ‖Delta.J z‖) := by
  obtain ⟨C,hC,h⟩ := Node.discSize_bounds
  have ht := Node.disc_mul_J_limit.norm.eventually (lt_mem_nhds (by norm_num : (1/2:ℝ) < ‖(1:ℂ)‖))
  obtain ⟨Y,hY⟩ : ∃ Y : ℝ, ∀ z : ℂ, Y ≤ z.im → 1/2 < ‖Node.disc z‖ * ‖Delta.J z‖ := by
    obtain ⟨S,hS,he⟩ := mem_comap.mp ht
    obtain ⟨Y,hY⟩ := eventually_atTop.mp hS
    exact ⟨Y,fun z hz => by rw [←norm_mul];exact he (hY _ hz)⟩
  let A := max (64*C) (max 2 (C*Y^6))
  refine ⟨A,lt_of_lt_of_le (by positivity) (le_max_left ..),fun z hz => ?_⟩
  have hp : 0 < z.im := by linarith
  have hd := norm_pos_iff.mpr (Node.disc_ne hp)
  have hj : 0 ≤ 1 + ‖Delta.J z‖ := by positivity
  obtain ⟨hu,hl⟩ := h z hp
  constructor
  · have he := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hz 6) hd.le
    unfold Node.discSize at hu
    refine le_trans ?_ (le_max_left ..)
    linarith only [hu,he]
  by_cases ht : Y ≤ z.im
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right ((le_max_left ..).trans (le_max_right ..)) hj)
    rw [←one_div]
    apply (div_le_iff₀ hd).mpr
    nlinarith only [hY z ht,hd]
  have he : ‖Node.disc z‖⁻¹ = (Node.discSize z)⁻¹ * z.im^6 := by
    rw [Node.discSize,mul_inv_rev,mul_right_comm,inv_mul_cancel₀ (pow_ne_zero _ hp.ne'),one_mul]
  rw [he]
  calc
    _ ≤ (C*(1 + ‖Delta.J z‖)) * Y^6 :=
      mul_le_mul hl (pow_le_pow_left₀ hp.le (le_of_not_ge ht) _) (by positivity) (by positivity)
    _ = (C*Y^6)*(1 + ‖Delta.J z‖) := mul_right_comm ..
    _ ≤ _ := mul_le_mul_of_nonneg_right ((le_max_right ..).trans (le_max_right ..)) hj

/-- The scale bounds are independent of the real part of the period. -/
theorem uniform_scale :
    ∃ c A : ℝ, 0 < c ∧ 0 < A ∧ ∀ D : Curve, 1/2 ≤ D.tau.im →
      D.w^12 = ((Real.pi:ℂ)^12 * Node.disc D.tau)⁻¹ →
      c ≤ ‖D.w‖ ∧ 12 * Real.posLog ‖D.w‖ ≤ A + Real.posLog ‖Delta.J D.tau‖ := by
  obtain ⟨C,hC,h⟩ := discriminant_bounds
  let p := Real.pi^12
  have hp : 0 < p := pow_pos Real.pi_pos _
  have ha : 0 ≤ Real.posLog (p⁻¹ * C) := Real.posLog_nonneg
  have hb := Real.log_pos (by norm_num : (1:ℝ) < 2)
  refine ⟨(1+p*C)⁻¹,Real.posLog (p⁻¹*C)+Real.log 2,by positivity,by positivity,?_⟩
  intro D hi hw
  have he : ‖D.w‖^12 = (p * ‖Node.disc D.tau‖)⁻¹ := by
    rw [←norm_pow,hw,norm_inv,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
  obtain ⟨hu,hl⟩ := h D.tau hi
  constructor
  · have hpow : ‖D.w‖⁻¹^12 ≤ p*C := by
      rw [inv_pow,he,inv_inv]
      exact mul_le_mul_of_nonneg_left hu hp.le
    have hle : ‖D.w‖⁻¹ ≤ 1+p*C := by
      rcases le_total ‖D.w‖⁻¹ 1 with h₁|h₁
      · exact h₁.trans (le_add_of_nonneg_right (mul_nonneg hp.le hC.le))
      exact ((le_self_pow₀ h₁ (by decide : 12 ≠ 0)).trans hpow).trans (le_add_of_nonneg_left zero_le_one)
    simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr (norm_pos_iff.mpr D.hw)) hle
  have hpow : ‖D.w‖^12 ≤ (p⁻¹*C)*(1+‖Delta.J D.tau‖) := by
    rw [he,mul_inv_rev,mul_comm (‖Node.disc D.tau‖⁻¹),mul_assoc]
    exact mul_le_mul_of_nonneg_left hl (by positivity)
  have he' := (Real.posLog_le_posLog (by positivity) hpow).trans Real.posLog_mul
  have hJ := Real.posLog_add (x:=1) (y:=‖Delta.J D.tau‖)
  rw [Real.posLog_pow] at he'
  rw [Real.posLog_one] at hJ
  linarith only [he',hJ]

/-- Regular algebraic centers with a uniform distance from the lattice. -/
theorem uniform_center :
    ∃ ε : ℝ, 0 < ε ∧ ∀ D : Curve, |D.tau.re| ≤ 1 → 1/2 ≤ D.tau.im →
      D.w^12 = ((Real.pi:ℂ)^12 * Node.disc D.tau)⁻¹ →
      ∃ u : D.Center, D.xFn u.z ∈ ({0,1,2,3} : Set ℂ) ∧ ‖u.z‖ ≤ 1+‖D.tau‖ ∧
        ε ≤ infDist u.z D.L.lattice := by
  obtain ⟨c,A,hc,_,hs⟩ := uniform_scale
  obtain ⟨ε,hε,he⟩ := uniform_center_clearance c hc
  refine ⟨ε,hε,fun D hr hi hw => ?_⟩
  obtain ⟨u,hu,hb⟩ := D.exists_small_center
  refine ⟨u,hu,hb,he D hr hi (hs D hi hw).1 u.z u.regular ?_⟩
  simp only [mem_insert_iff,mem_singleton_iff] at hu
  rcases hu with h|h|h|h <;> rw [h] <;> norm_num

end
end ZilberPink.Schneider

/-!
## Uniform analytic quotients on growing disks

A disk of twice the radius contains a nearest lattice point for
each argument in the disk. Its double factor absorbs the pole.
Normalizing at a regular center makes the denominator one there.
-/

namespace ZilberPink.Schneider

open Metric
noncomputable section

private theorem lattice_disk (D : Curve) (hr : |D.tau.re| ≤ 1) (hi : 1/2 ≤ D.tau.im)
    (T : ℝ) (hT : 1 ≤ T) : ∃ s : Finset ℂ,
    (∀ z, z ∈ s ↔ z ∈ D.L.lattice ∧ ‖z‖ ≤ 2*T) ∧ (s.card : ℝ) ≤ (15*T)^2 := by
  let k := ⌈6*T⌉₊
  let a := Finset.Icc (-(k:ℤ)) (k:ℤ)
  let g := fun t : ℤ × ℤ => (t.1:ℂ)*D.L.ω₁ + t.2*D.L.ω₂
  let s := ((a ×ˢ a).image g).filter (fun z => ‖z‖ ≤ 2*T)
  have hmem (i : ℤ) (h : |(i:ℝ)| ≤ 6*T) : i ∈ a := by
    have ht : |(i:ℝ)| ≤ k := h.trans (Nat.le_ceil _)
    have he : |i| ≤ k := by exact_mod_cast ht
    exact Finset.mem_Icc.mpr (abs_le.mp he)
  refine ⟨s,fun z => ?_,?_⟩
  · rw [Finset.mem_filter]
    constructor
    · rintro ⟨hg,hz⟩
      obtain ⟨⟨i,j⟩,_,rfl⟩ := Finset.mem_image.mp hg
      exact ⟨PeriodPair.mem_lattice.mpr ⟨i,j,rfl⟩,hz⟩
    rintro ⟨h,hz⟩
    obtain ⟨i,j,he⟩ := PeriodPair.mem_lattice.mp h
    have h₁ : |(j:ℝ)| ≤ 4*T := by
      have hb := (Complex.abs_im_le_norm z).trans hz
      rw [show z.im = (j:ℝ)*D.tau.im by simp [←he,D.first,Curve.tau],
        abs_mul,abs_of_nonneg (show 0 ≤ D.tau.im from D.positive.le)] at hb
      linarith [mul_le_mul_of_nonneg_left hi (abs_nonneg (j:ℝ))]
    have h₂ : |(i:ℝ)| ≤ 6*T := by
      rw [show (i:ℝ) = z.re - (j:ℝ)*D.tau.re by simp [←he,D.first,Curve.tau]]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul]
      linarith [Complex.abs_re_le_norm z,mul_le_of_le_one_right (abs_nonneg (j:ℝ)) hr]
    exact ⟨Finset.mem_image.mpr ⟨(i,j),Finset.mem_product.mpr ⟨hmem i h₂,hmem j (by linarith)⟩,he⟩,hz⟩
  have ha : a.card = 2*k+1 := by unfold a; rw [Int.card_Icc]; omega
  have hcard : s.card ≤ (2*k+1)^2 := by
    refine ((Finset.card_filter_le _ _).trans Finset.card_image_le).trans_eq ?_
    rw [Finset.card_product,ha,pow_two]
  have hk : (k:ℝ) < 6*T+1 := Nat.ceil_lt_add_one (by positivity)
  refine le_trans (show (s.card:ℝ) ≤ (2*(k:ℝ)+1)^2 by exact_mod_cast hcard) ?_
  exact pow_le_pow_left₀ (by positivity) (by linarith) _

private theorem log_le_self {x : ℝ} (hx : 0 ≤ x) : Real.posLog x ≤ x :=
  max_le hx (Real.log_le_self hx)

private theorem log_prod (s : Finset ℂ) (f : ℂ → ℝ) {A : ℝ}
    (h : ∀ a ∈ s, 0 ≤ f a ∧ f a ≤ A) :
    Real.posLog (∏ a ∈ s, f a ^ 2) ≤ 2 * (s.card:ℝ) * A := by
  refine (Real.posLog_prod _ _).trans ?_
  calc
    _ ≤ ∑ _a ∈ s, 2*A := Finset.sum_le_sum fun a ha => by
      rw [Real.posLog_pow]
      exact mul_le_mul_of_nonneg_left ((log_le_self (h a ha).1).trans (h a ha).2) (by positivity)
    _ = _ := by simp only [Finset.sum_const,nsmul_eq_mul]; ring

private theorem pole_log {C : ℝ} (hC : 0 < C) (D : Curve) {a z : ℂ} (ha : a ∈ D.L.lattice)
    {T : ℝ} (ht : ‖z-a‖ ≤ T)
    (h : ‖D.L.weierstrassP z‖ ≤ (‖z-a‖^2)⁻¹ + C*‖z-a‖) :
    Real.posLog ‖D.pole a z‖ ≤ 2*Real.posLog ‖D.w‖ + (1+C*T^3) := by
  have hT := (norm_nonneg _).trans ht
  have hpos : 0 ≤ 1+C*T^3 := by positivity
  by_cases hz : z = a
  · rw [hz,D.pole_self,norm_pow,Real.posLog_pow]
    exact le_add_of_nonneg_right hpos
  have he := pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz))
  have hd : ‖z-a‖^2 * ‖D.L.weierstrassP z‖ ≤ 1+C*T^3 := by
    calc
      _ ≤ ‖z-a‖^2 * ((‖z-a‖^2)⁻¹ + C*‖z-a‖) := mul_le_mul_of_nonneg_left h (by positivity)
      _ = 1+C*‖z-a‖^3 := by rw [mul_add,mul_inv_cancel₀ he]; ring
      _ ≤ _ := by gcongr
  rw [D.pole_eq ha hz,Curve.xFn,norm_mul,norm_mul,norm_pow,norm_pow,mul_left_comm]
  refine Real.posLog_mul.trans (add_le_add ?_ ((log_le_self (by positivity)).trans hd))
  rw [Real.posLog_pow]
  rfl

/-- An analytic quotient for the entire disk, normalized at a point of given clearance. -/
theorem uniform_disk_quotient (ε : ℝ) (hε : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∀ D : Curve, |D.tau.re| ≤ 1 → 1/2 ≤ D.tau.im →
      ∀ u : ℂ, ε ≤ infDist u D.L.lattice → ∀ T : ℝ, 1 ≤ T →
      ∃ g f : ℂ → ℂ, g u = 1 ∧ ∀ z, ‖z‖ ≤ T →
        AnalyticAt ℂ g z ∧ AnalyticAt ℂ f z ∧
        Real.posLog ‖g z‖ ≤ A*T^3 ∧ Real.posLog ‖f z‖ ≤ 2*Real.posLog ‖D.w‖ + A*T^3 ∧
        (z ∉ D.L.lattice → g z ≠ 0 ∧ f z = g z * D.xFn z) := by
  obtain ⟨C,hC,hP⟩ := uniform_weierstrass
  let A := 1+C+450*(3+ε⁻¹)
  refine ⟨A,by unfold A;positivity,?_⟩
  intro D hr hi u hu T hT
  obtain ⟨s,hs,hcard⟩ := lattice_disk D hr hi T hT
  have hn (z : ℂ) (hz : z ∉ D.L.lattice) : denominator s z ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun a ha => pow_ne_zero _ (sub_ne_zero.mpr fun e => hz (e.symm ▸ ((hs a).mp ha).1))
  have hu' : u ∉ D.L.lattice :=
    (D.L.isClosed_lattice.notMem_iff_infDist_pos ⟨0,D.L.lattice.zero_mem⟩).mpr (hε.trans_le hu)
  let b := (denominator s u)⁻¹
  have hb : Real.posLog ‖b‖ ≤ 2 * (s.card:ℝ) * ε⁻¹ := by
    simp only [b,denominator,norm_inv,norm_prod,norm_pow,← Finset.prod_inv_distrib,←inv_pow]
    apply log_prod
    intro a ha
    refine ⟨by positivity,inv_anti₀ hε (hu.trans ?_)⟩
    rw [←dist_eq_norm]
    exact infDist_le_dist_of_mem ((hs a).mp ha).1
  let g := fun z => denominator s z * b
  let f := fun z => D.numerator s z * b
  refine ⟨g,f,mul_inv_cancel₀ (hn u hu'),fun z hz => ?_⟩
  have hz' : z ∈ D.L.lattice → z ∈ s := fun h => (hs z).mpr ⟨h,by linarith⟩
  refine ⟨(analytic_denominator s z).mul analyticAt_const,
    (D.analytic_numerator (fun _ ha => ((hs _).mp ha).1) hz').mul analyticAt_const,?_⟩
  have hden (t : Finset ℂ) (ht : t ⊆ s) : Real.posLog ‖denominator t z‖ ≤ 2*(s.card:ℝ)*(3*T) := by
    simp only [denominator,norm_prod,norm_pow]
    refine (log_prod t _ (A:=3*T) ?_).trans ?_
    · intro a ha
      exact ⟨norm_nonneg _,(norm_sub_le z a).trans (by linarith [((hs a).mp (ht ha)).2])⟩
    gcongr
  obtain ⟨a,ha,he⟩ := D.L.isClosed_lattice.exists_infDist_eq_dist ⟨0,D.L.lattice.zero_mem⟩ z
  rw [dist_eq_norm] at he
  have hdist : ‖z-a‖ ≤ T := by
    have hh := infDist_le_dist_of_mem (x:=z) D.L.lattice.zero_mem
    rw [he,dist_zero_right] at hh
    exact hh.trans hz
  have ha' : a ∈ s := by
    refine (hs a).mpr ⟨ha,?_⟩
    have hh := norm_sub_norm_le a z
    rw [norm_sub_rev] at hh
    linarith
  have hz'' : z ∉ s.erase a := by
    intro h
    obtain ⟨hza,hzs⟩ := Finset.mem_erase.mp h
    rw [infDist_zero_of_mem ((hs z).mp hzs).1] at he
    exact hza (sub_eq_zero.mp (norm_eq_zero.mp he.symm))
  have hp := (abs_le.mp (hP D.L D.first hr hi z)).2
  rw [he] at hp
  have hp' := pole_log hC D ha hdist (by linarith only [hp])
  have htotal : 1+C*T^3+2*(s.card:ℝ)*(3*T)+2*(s.card:ℝ)*ε⁻¹ ≤ A*T^3 := by
    calc
      _ ≤ T^3+C*T^3+2*(15*T)^2*(3*T)+2*(15*T)^2*(ε⁻¹*T) := by
        have h₁ : 1 ≤ T^3 := one_le_pow₀ hT
        have h₂ : ε⁻¹ ≤ ε⁻¹*T := le_mul_of_one_le_right (by positivity) hT
        gcongr
      _ = _ := by unfold A;ring
  refine ⟨?_,?_,?_⟩
  · rw [show g z = denominator s z*b from rfl,norm_mul]
    refine Real.posLog_mul.trans ?_
    linarith only [hden s (Finset.Subset.refl _),hb,htotal,show 0 ≤ 1+C*T^3 by positivity]
  · rw [show f z = D.numerator s z*b from rfl,D.numerator_pole ha' ha hz'',norm_mul,norm_mul]
    refine Real.posLog_mul.trans ((add_le_add_left Real.posLog_mul _).trans ?_)
    linarith only [hp',hden (s.erase a) (Finset.erase_subset _ _),hb,htotal]
  intro h
  refine ⟨mul_ne_zero (hn z h) (inv_ne_zero (hn u hu')),?_⟩
  have ht : z ∉ s := fun he => h ((hs z).mp he).1
  unfold f g Curve.numerator
  rw [if_neg ht]
  ring

/-- The speed can be zero. Applying the disk quotient to the affine ray
introduces no factor depending on the reciprocal of its speed. -/
theorem uniform_ray_quotient (ε : ℝ) (hε : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∀ D : Curve, |D.tau.re| ≤ 1 → 1/2 ≤ D.tau.im →
      ∀ u b : ℂ, ε ≤ infDist u D.L.lattice → ∀ B R : ℝ, 1 ≤ B → 1 ≤ R → ‖u‖ ≤ B → ‖b‖ ≤ B →
      ∃ g f : ℂ → ℂ, g 0 = 1 ∧ ∀ t, ‖t‖ ≤ R →
        AnalyticAt ℂ g t ∧ AnalyticAt ℂ f t ∧
        Real.posLog ‖g t‖ ≤ A*(B*R)^3 ∧ Real.posLog ‖f t‖ ≤ 2*Real.posLog ‖D.w‖ + A*(B*R)^3 ∧
        (u+b*t ∉ D.L.lattice → g t ≠ 0 ∧ f t = g t * D.xFn (u+b*t)) := by
  obtain ⟨A,hA,h⟩ := uniform_disk_quotient ε hε
  refine ⟨8*A,by positivity,?_⟩
  intro D hr hi u b hc B R hB hR hu hb
  have hBR := le_mul_of_one_le_right (show 0 ≤ B by positivity) hR
  obtain ⟨g,f,h₀,hf⟩ := h D hr hi u hc (2*(B*R)) (by linarith)
  let Z := fun t => u + b*t
  refine ⟨g ∘ Z,f ∘ Z,by simpa [Z] using h₀,fun t ht => ?_⟩
  have ha : AnalyticAt ℂ Z t := analyticAt_const.add (analyticAt_const.mul analyticAt_id)
  have hz : ‖Z t‖ ≤ 2*(B*R) := by
    have he := norm_add_le u (b*t)
    rw [norm_mul] at he
    change ‖u+b*t‖ ≤ _
    linarith [mul_le_mul hb ht (norm_nonneg t) (show 0 ≤ B by positivity)]
  obtain ⟨hg,hf,hg',hf',he⟩ := hf (Z t) hz
  rw [show 8*A*(B*R)^3 = A*(2*(B*R))^3 by ring]
  exact ⟨hg.comp ha,hf.comp ha,hg',hf',he⟩

end
end ZilberPink.Schneider
