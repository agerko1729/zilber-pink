import Mathlib.NumberTheory.NumberField.House
import ZilberPink.HeckeRatio.Bounds

/-!
# Hecke correspondences in disk coordinates
-/

/-!
## The phase of a Hecke correspondence at a CM period
-/

namespace ZilberPink.Legendre.CM.Disk

open Coordinates.UpperCharts
noncomputable section

def phase (A : MatZ) (z : ℂ) := star (row A z 1) / row A z 1

theorem slope_alg {z : ℂ} (hz : QuadraticSlope z) : IsAlgebraic ℚ z := by
  obtain ⟨a, b, he⟩ := hz
  have ha : IsAlgebraic ℚ ((a:ℂ)/2) := by simpa using isAlgebraic_algebraMap (A := ℂ) (a/2)
  have hb : IsAlgebraic ℚ (b:ℂ) := isAlgebraic_algebraMap (A := ℂ) b
  have hv : IsAlgebraic ℚ (z-(a:ℂ)/2) := by
    apply IsAlgebraic.of_pow (n := 2) (by decide)
    rw [show (z-(a:ℂ)/2)^2 = b+((a:ℂ)/2)^2 by linear_combination he]
    exact hb.add (ha.pow 2)
  simpa only [sub_add_cancel] using hv.add ha

theorem phase_alg {z : ℂ} (hz' : QuadraticSlope z) (A : MatZ) : IsAlgebraic ℚ (phase A z) := by
  have hz := slope_alg hz'
  have hi (a : ℤ) : IsIntegral ℚ (a:ℂ) := by
    simpa using isIntegral_algebraMap (A := ℂ) (x := (a:ℚ))
  have hu : IsIntegral ℚ (row A z 1) := ((hi _).mul hz.isIntegral).add (hi _)
  have hv : IsIntegral ℚ (star (row A z 1)) := hu.map (starRingEnd ℂ).toRatAlgHom
  rw [phase, div_eq_mul_inv]
  exact (hv.mul hu.inv).isAlgebraic

end
end ZilberPink.Legendre.CM.Disk

/-!
## A Liouville estimate for the phase at a CM period

For fixed upper half-plane periods the determinant controls the bottom
row. Multiplying the difference between its phase and an algebraic
root by the automorphy factor gives a linear form in that row with
fixed algebraic coefficients. After clearing denominators, its field
norm is a nonzero integer whenever the difference is nonzero.
-/

namespace ZilberPink.Legendre.CM.Disk

open Coordinates.UpperCharts NumberField
open scoped NumberField
noncomputable section

private theorem integral_gap {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ)
    {x : K} (hi : IsIntegral ℤ x) (hx : x ≠ 0) :
    1 ≤ ‖σ x‖ * house x ^ (Module.finrank ℚ K - 1) := by
  let u : 𝓞 K := ⟨x, hi⟩
  have hu : u ≠ 0 := fun h => hx (congrArg (fun t : 𝓞 K => (t:K)) h)
  apply le_trans _ (norm_norm_le_norm_mul_house_pow x σ)
  change 1 ≤ ‖Algebra.norm ℚ (u:K)‖
  rw [←Algebra.coe_norm_int, ←Rat.norm_cast_real, Rat.cast_intCast, Real.norm_eq_abs]
  exact_mod_cast Int.one_le_abs (Algebra.norm_ne_zero_iff.mpr hu : Algebra.norm ℤ u ≠ 0)

private theorem linear_gap {a b : ℂ} (ha : IsIntegral ℚ a) (hb : IsIntegral ℚ b) :
    ∃ (C : ℝ) (k : ℕ), 0 < C ∧ ∀ (c d : ℤ) (R : ℝ), |(c:ℝ)| ≤ R → |(d:ℝ)| ≤ R →
      (c:ℂ)*a+d*b ≠ 0 → 1 ≤ C*R^k*‖(c:ℂ)*a+d*b‖ := by
  classical
  let K := IntermediateField.adjoin ℚ {a, b}
  have : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_adjoin (by
    rintro _ (rfl|rfl)
    · exact ha
    exact hb)
  have : NumberField K := NumberField.of_module_finite ℚ _
  let x : K := ⟨a, IntermediateField.subset_adjoin ℚ _ (by simp)⟩
  let y : K := ⟨b, IntermediateField.subset_adjoin ℚ _ (by simp)⟩
  obtain ⟨D, hD, h⟩ := exists_integral_multiples ℤ ℚ ({x, y} : Finset K)
  let u := (D:K)*x
  let v := (D:K)*y
  have hu : IsIntegral ℤ u := by simpa only [zsmul_eq_mul] using h x (by simp)
  have hv : IsIntegral ℤ v := by simpa only [zsmul_eq_mul] using h y (by simp)
  let B := house u + house v + 1
  have hB : 0 < B := by unfold B; linarith only [house_nonneg u, house_nonneg v]
  let k := Module.finrank ℚ K - 1
  have hD' : (D:ℂ) ≠ 0 := Int.cast_ne_zero.mpr hD
  refine ⟨‖(D:ℂ)‖*B^k, k, by positivity, fun c d R hc hd hn => ?_⟩
  let t := (c:K)*u+d*v
  have hi (n : ℤ) : IsIntegral ℤ (n:K) := isIntegral_algebraMap (A := K) (x := n)
  have ht : IsIntegral ℤ t := ((hi c).mul hu).add ((hi d).mul hv)
  have he : algebraMap K ℂ t = (D:ℂ)*((c:ℂ)*a+d*b) := by
    change (c:ℂ)*(D*a)+d*(D*b) = _
    ring
  have ht' : t ≠ 0 := (map_ne_zero (algebraMap K ℂ)).mp (he.trans_ne (mul_ne_zero hD' hn))
  have hR : 0 ≤ R := (abs_nonneg _).trans hc
  have hsize : house t ≤ B*R := calc
    _ ≤ house ((c:K)*u) + house ((d:K)*v) := house_add_le ..
    _ ≤ house (c:K)*house u + house (d:K)*house v :=
      add_le_add (house_mul_le ..) (house_mul_le ..)
    _ ≤ R*house u + R*house v := by
      simp only [house_intCast, Int.cast_abs]
      exact add_le_add (mul_le_mul_of_nonneg_right hc (house_nonneg u))
        (mul_le_mul_of_nonneg_right hd (house_nonneg v))
    _ ≤ _ := by unfold B; linarith only [hR]
  calc
    1 ≤ ‖algebraMap K ℂ t‖ * house t ^ k := integral_gap _ ht ht'
    _ ≤ ‖algebraMap K ℂ t‖ * (B*R)^k :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (house_nonneg t) hsize k) (norm_nonneg _)
    _ = _ := by rw [he, norm_mul, mul_pow]; ring

private theorem row_size {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im) :
    ∃ B : ℝ, 0 < B ∧ ∀ (A : MatZ) (N : ℕ), 0 < N → A.det = N → frac A z = w →
      ‖row A z 1‖ ≤ B*N ∧ |(A 1 0:ℝ)| ≤ B*N ∧ |(A 1 1:ℝ)| ≤ B*N := by
  let r := 1 + z.im / w.im
  let t := r / z.im
  let B := r + t + t*‖z‖
  have hr : 0 < r := by unfold r; positivity
  have ht : 0 < t := div_pos hr hz
  have h₀ : 0 ≤ t*‖z‖ := by positivity
  refine ⟨B, by unfold B; positivity, fun A N hn ha he => ?_⟩
  have hdet : 0 < A.det := ha.symm ▸ Int.natCast_pos.mpr hn
  have hu := row_ne hdet hz
  have hi := frac_im A z
  rw [he, ha, Int.cast_natCast, ←Complex.sq_norm, eq_div_iff (pow_ne_zero _ (norm_ne_zero_iff.mpr hu))] at hi
  have hs : ‖row A z 1‖^2 = z.im / w.im * N := by
    rw [div_mul_eq_mul_div, eq_div_iff hw.ne']
    linear_combination hi
  have hN : (1:ℝ) ≤ N := Nat.one_le_cast.mpr hn
  have hrow : ‖row A z 1‖ ≤ r*N := by
    rw [show r*(N:ℝ) = N + ‖row A z 1‖^2 by rw [hs]; unfold r; ring]
    nlinarith only [hN, sq_nonneg (‖row A z 1‖-1)]
  have hc : |(A 1 0:ℝ)| ≤ t*N := by
    unfold t
    rw [div_mul_eq_mul_div, le_div_iff₀ hz]
    apply le_trans _ hrow
    simpa [row, Complex.mul_im, abs_mul, abs_of_pos hz] using Complex.abs_im_le_norm (row A z 1)
  have hd : |(A 1 1:ℝ)| ≤ (r+t*‖z‖)*N := calc
    _ = ‖row A z 1 - (A 1 0:ℂ)*z‖ := by simp [row]
    _ ≤ ‖row A z 1‖ + ‖(A 1 0:ℂ)*z‖ := norm_sub_le ..
    _ ≤ r*N+(t*N)*‖z‖ := by
      rw [norm_mul, Complex.norm_intCast]
      exact add_le_add hrow (mul_le_mul_of_nonneg_right hc (norm_nonneg _))
    _ = _ := by ring
  refine ⟨hrow.trans ?_, hc.trans ?_, hd.trans ?_⟩ <;>
    apply mul_le_mul_of_nonneg_right _ (by positivity) <;> unfold B <;> linarith

private def Separated (z w : ℂ) (f : MatZ → ℂ) : Prop :=
  ∃ (C : ℝ) (k : ℕ), 0 < C ∧ ∀ (A : MatZ) (N : ℕ), 0 < N → A.det = N → frac A z = w →
    f A ≠ 0 → 1 ≤ C*(N:ℝ)^k*‖f A‖

private theorem Separated.const (z w x : ℂ) : Separated z w (fun _ => x) := by
  by_cases hx : x = 0
  · exact ⟨1, 0, zero_lt_one, fun _ _ _ _ _ h => (h hx).elim⟩
  refine ⟨‖x‖⁻¹, 0, by positivity, fun _ _ _ _ _ _ => ?_⟩
  rw [pow_zero, mul_one, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

private theorem Separated.mul {z w : ℂ} {f g : MatZ → ℂ}
    (hf : Separated z w f) (hg : Separated z w g) :
    Separated z w (fun A => f A * g A) := by
  obtain ⟨B, j, hB, h⟩ := hf
  obtain ⟨C, k, hC, h'⟩ := hg
  refine ⟨B*C, j+k, mul_pos hB hC, fun A N hn ha he hv => ?_⟩
  calc
    1 ≤ (B*(N:ℝ)^j*‖f A‖) * (C*(N:ℝ)^k*‖g A‖) :=
      one_le_mul_of_one_le_of_one_le (h A N hn ha he (left_ne_zero_of_mul hv))
        (h' A N hn ha he (right_ne_zero_of_mul hv))
    _ = _ := by rw [norm_mul, pow_add]; ring

private theorem phase_gap {z w α : ℂ} (hz : 0 < z.im) (hw : 0 < w.im)
    (hz' : QuadraticSlope z) (hα : IsIntegral ℚ α) :
    Separated z w (fun A => phase A z - α) := by
  have hz₀ := (slope_alg hz').isIntegral
  have hz₁ : IsIntegral ℚ (star z) := hz₀.map (starRingEnd ℂ).toRatAlgHom
  obtain ⟨B, hB, h⟩ := row_size hz hw
  obtain ⟨C, k, hC, h'⟩ := linear_gap (hz₁.sub (hα.mul hz₀)) (isIntegral_one.sub hα)
  refine ⟨C*B^(k+1), k+1, by positivity, fun A N hn ha he hv => ?_⟩
  have hdet : 0 < A.det := ha.symm ▸ Int.natCast_pos.mpr hn
  have hu := row_ne hdet hz
  obtain ⟨hr, hc, hd⟩ := h A N hn ha he
  have hid : (phase A z - α) * row A z 1 =
      (A 1 0:ℂ)*(star z - α*z) + A 1 1*(1-α) := by
    rw [sub_mul, phase, div_mul_cancel₀ _ hu]
    simp only [row, star_add, star_mul, star_intCast]
    ring
  have hl := h' (A 1 0) (A 1 1) (B*N) hc hd (hid.symm.trans_ne (mul_ne_zero hv hu))
  rw [←hid, norm_mul] at hl
  calc
    1 ≤ C*(B*N)^k*(‖phase A z - α‖*‖row A z 1‖) := hl
    _ ≤ C*(B*N)^k*(‖phase A z - α‖*(B*N)) := by gcongr
    _ = _ := by rw [mul_pow, pow_succ, pow_succ]; ring

open Polynomial

/-- For fixed source and target periods with CM source, a nonzero evaluation
at the phase cannot decay faster than a power of the determinant. -/
theorem phase_bound {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im) (hz' : QuadraticSlope z)
    (P : Polynomial ↥(algebraicClosure ℚ ℂ)) :
    ∃ (C : ℝ) (k : ℕ), 0 < C ∧ ∀ (A : MatZ) (N : ℕ), 0 < N → A.det = N → frac A z = w →
      aeval (phase A z) P ≠ 0 → 1 ≤ C*(N:ℝ)^k*‖aeval (phase A z) P‖ := by
  let F := ↥(algebraicClosure ℚ ℂ)
  have : IsAlgClosed F := (algebraicClosure.isAlgClosure ℚ ℂ).1
  have hf (s : Multiset F) :
      Separated z w (fun A => (s.map (fun x : F => phase A z - (x:ℂ))).prod) := by
    induction s using Multiset.induction_on with
    | empty =>
      simp only [Multiset.map_zero, Multiset.prod_zero]
      exact Separated.const z w 1
    | cons x s ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons]
      exact (phase_gap hz hw hz' (mem_algebraicClosure_iff.mp x.property).isIntegral).mul ih
  have he (v : ℂ) :
      aeval v P = (P.leadingCoeff:ℂ) * (P.roots.map (fun x : F => v-(x:ℂ))).prod := by
    have h := congrArg (aeval v) (IsAlgClosed.splits P).eq_prod_roots
    rw [map_mul, aeval_C, map_multiset_prod, Multiset.map_map] at h
    simp only [Function.comp_def, map_sub, aeval_X, aeval_C] at h
    exact h
  change Separated z w (fun A => aeval (phase A z) P)
  simp only [he]
  exact (Separated.const z w (P.leadingCoeff:ℂ)).mul (hf P.roots)

end
end ZilberPink.Legendre.CM.Disk

/-!
## Local disk coordinates for the modular correspondence

A matrix taking one period to another acts by a rotation in
the centered disk coordinates. Among such matrices the phase
determines the entire fractional linear map.
-/

namespace ZilberPink.Legendre.CM.Disk

open Filter Set Coordinates.UpperCharts
open scoped Topology
noncomputable section
variable {A B : MatZ} {z w p : ℂ}

def coord (z p : ℂ) : ℂ := (p-z)/(p-star z)

def parameter (z s : ℂ) : ℂ := (z-s*star z)/(1-s)

def jDisk (z s : ℂ) : ℂ := Andre.j (parameter z s)

theorem denom_ne (hz : 0 < z.im) (hp : 0 < p.im) : p-star z ≠ 0 := by
  intro h
  have he := congrArg Complex.im (sub_eq_zero.mp h)
  change p.im = -z.im at he
  linarith

theorem param_coord (hz : 0 < z.im) (hp : 0 < p.im) : parameter z (coord z p) = p := by
  have h₁ := denom_ne hz hp
  have h₂ := denom_ne hz hz
  have hd : 1 - coord z p = (z-star z)/(p-star z) := by
    unfold coord
    field_simp
    ring
  rw [parameter, hd, coord]
  field_simp
  ring

theorem coord_param (hz : 0 < z.im) {s : ℂ} (h : 1-s ≠ 0) : coord z (parameter z s) = s := by
  have h₂ := denom_ne hz hz
  have hd : parameter z s - star z = (z-star z)/(1-s) := by
    unfold parameter
    field_simp
    ring
  rw [coord, hd, parameter]
  field_simp
  ring

@[simp] theorem param_zero (z : ℂ) : parameter z 0 = z := by simp [parameter]
@[simp] theorem coord_center (z : ℂ) : coord z z = 0 := by simp [coord]
@[simp] theorem jDisk_zero (z : ℂ) : jDisk z 0 = Andre.j z := by simp [jDisk]

theorem analytic_parameter (z : ℂ) : AnalyticAt ℂ (parameter z) 0 :=
  (analyticAt_const.sub (analyticAt_id.mul analyticAt_const)).div
    (analyticAt_const.sub analyticAt_id) (sub_ne_zero.mpr one_ne_zero)

theorem tendsto_parameter (z : ℂ) : Tendsto (parameter z) (𝓝 0) (𝓝 z) := by
  simpa using (analytic_parameter z).continuousAt.tendsto

theorem tendsto_coord (hz : 0 < z.im) : Tendsto (coord z) (𝓝 z) (𝓝 0) := by
  have h : ContinuousAt (coord z) z :=
    (continuousAt_id.sub continuousAt_const).div (continuousAt_id.sub continuousAt_const) (denom_ne hz hz)
  simpa using h.tendsto

theorem coord_bound (hz : 0 < z.im) (hp : 0 < p.im) : ‖coord z p‖ ≤ z.im⁻¹ * ‖p-z‖ := by
  rw [coord, norm_div, inv_mul_eq_div]
  apply div_le_div_of_nonneg_left (norm_nonneg _) hz
  have he := (le_abs_self (p-star z).im).trans (Complex.abs_im_le_norm (p-star z))
  change p.im - -z.im ≤ _ at he
  linarith

theorem analytic_jDisk (hz : 0 < z.im) : AnalyticAt ℂ (jDisk z) 0 := by
  have h : AnalyticAt ℂ Andre.j (parameter z 0) := by
    rw [param_zero]
    exact (Delta.modular_J.analytic z hz).add analyticAt_const
  exact h.comp (analytic_parameter z)

theorem phase_norm (hA : 0 < A.det) (hz : 0 < z.im) : ‖phase A z‖ = 1 := by
  rw [phase, norm_div, norm_star, div_self (norm_ne_zero_iff.mpr (row_ne hA hz))]

private theorem row_star (A : MatZ) (z : ℂ) (i : Fin 2) : row A (star z) i = star (row A z i) := by
  simp [row, mul_comm]

private theorem frac_diff (A : MatZ) (p z : ℂ) (h : row A p 1 ≠ 0) (h' : row A z 1 ≠ 0) :
    frac A p - frac A z = (A.det:ℂ)*(p-z)/(row A p 1*row A z 1) := by
  unfold frac
  field_simp
  unfold row
  rw [Matrix.det_fin_two]
  push_cast
  ring

theorem coord_frac (hA : 0 < A.det) (hz : 0 < z.im) (hp : 0 < p.im) :
    coord (frac A z) (frac A p) = phase A z * coord z p := by
  have h := row_ne hA hp
  have h' := row_ne hA hz
  have hh : star (row A z 1) ≠ 0 := by simpa using h'
  have h'' : row A (star z) 1 ≠ 0 := by rwa [row_star]
  have hs : star (frac A z) = frac A (star z) := by
    rw [frac, frac, row_star, row_star]
    exact map_div₀ (starRingEnd ℂ) _ _
  have hd : (A.det:ℂ) ≠ 0 := by exact_mod_cast hA.ne'
  have hu := denom_ne hz hp
  rw [coord, hs, frac_diff A p z h h', frac_diff A p (star z) h h'', row_star, phase, coord]
  field_simp

theorem frac_param (hA : 0 < A.det) (hz : 0 < z.im) (hp : 0 < p.im) (h : frac A z = w) :
    frac A p = parameter w (phase A z * coord z p) := by
  rw [←h, ←coord_frac hA hz hp, param_coord (frac_pos hA hz) (frac_pos hA hp)]

theorem frac_eq_of_phase (hA : 0 < A.det) (hB : 0 < B.det) (hz : 0 < z.im) (hp : 0 < p.im)
    (hc : frac A z = frac B z) (he : phase A z = phase B z) : frac A p = frac B p := by
  rw [frac_param hA hz hp hc, he, ←frac_param hB hz hp rfl]

end
end ZilberPink.Legendre.CM.Disk
