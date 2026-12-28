import ZilberPink.BoundaryMatch.CuspRatios
import ZilberPink.ModularCusp.Periods
import ZilberPink.BoundaryMatch.LocalBounds
import ZilberPink.BoundaryMatch.Primes
import ZilberPink.BoundaryMatch.DoublePole

/-!
# An algebraic power ratio and a torsion power ratio at three poles
-/

/-!
## Logarithmic separation at a variable quadratic root

Taking roots of fixed order preserves bounded degree and linear
growth of the number of bits. Completing the square allows either
root and includes vanishing discriminant. Both integral fractional
linear maps and the integer shift can vary with the quadratic.
-/

namespace ZilberPink.RatioLog.BitBound

open Precision Precision.LineApprox
noncomputable section
variable {X : Type*} {k : X → ℕ} {f : X → ℂ}

theorem of_pow {n : ℕ} (hn : 0 < n) (hf : BitBound (fun i => f i ^ n) k) : BitBound f k := by
  obtain ⟨d, a, h⟩ := hf
  refine ⟨n * d, 4 * a * (n * d), fun i => ?_⟩
  obtain ⟨K, hK, v, hv, hd, hs⟩ := h i
  letI := hK
  obtain ⟨L, hL, _, hu, hdim, hheight⟩ := Legendre.CM.Node.root_field_height v hn hv.symm
  letI := hL
  let u : L := ⟨f i, hu⟩
  have hh : HeightLE u (2 * (a * (k i + 1))) := by
    apply height_iff.mpr
    have hp : 0 ≤ absoluteHeight u := by unfold absoluteHeight; positivity
    exact (le_mul_of_one_le_left hp (by exact_mod_cast hn : (1 : ℝ) ≤ n)).trans
      (hheight.le.trans (height_iff.mp (height_scaled hs)))
  rw [show 4 * a * (n * d) * (k i + 1) = 2 * (2 * (a * (k i + 1)) * (n * d)) by ring]
  exact bounded_height hh (hdim.trans (Nat.mul_le_mul_left _ hd))

theorem quadratic {a b c : X → ℂ} (ha : BitBound a k) (hb : BitBound b k) (hc : BitBound c k)
    (hn : ∀ i, a i ≠ 0) (he : ∀ i, a i * f i ^ 2 + b i * f i + c i = 0) : BitBound f k := by
  have h₂ : BitBound (fun _ : X => (2 : ℂ)) k :=
    const (by simpa using isAlgebraic_algebraMap (A := ℂ) (2 : ℚ))
  let g := fun i => 2 * a i * f i + b i
  have hg : BitBound g k := by
    apply of_pow (by decide : 0 < 2)
    have hd : (fun i => g i ^ 2) = fun i => b i ^ 2 - 2 ^ 2 * a i * c i := by
      funext i
      unfold g
      linear_combination 4 * a i * he i
    rw [hd]
    exact (hb.pow 2).sub (((h₂.pow 2).mul ha).mul hc)
  have ho : f = fun i => (g i - b i) / (2 * a i) := by
    funext i
    exact (eq_div_iff (mul_ne_zero (by norm_num) (hn i))).mpr (by unfold g; ring)
  rw [ho]
  exact (hg.sub hb).div (h₂.mul ha)

end
end ZilberPink.RatioLog.BitBound

namespace ZilberPink.Legendre.CM.TripleCusp

open RatioLog TwoPoles Filter
open private budget from ZilberPink.BoundaryMatch.Ordinary
noncomputable section

private structure RootSample where
  k : ℕ
  A : MatZ
  B : MatZ
  l : ℤ
  small_A : ∀ i j, |A i j| ≤ 2^k
  small_B : ∀ i j, |B i j| ≤ 2^k
  small_l : |l| ≤ 2^k
  u : ℂ
  a : ℤ
  b : ℤ
  c : ℤ
  leading : a ≠ 0
  root : a * u^2 + b * u + c = 0
  small_a : |a| ≤ 2^k
  small_b : |b| ≤ 2^k
  small_c : |c| ≤ 2^k

private theorem root_bits (m n : ℕ) :
    BitBound (fun s : RootSample => m * frac s.A s.u - n * frac s.B s.u - s.l) RootSample.k := by
  let k := RootSample.k
  have hu : BitBound RootSample.u k :=
    BitBound.quadratic (BitBound.int _ RootSample.small_a) (BitBound.int _ RootSample.small_b)
      (BitBound.int _ RootSample.small_c) (fun s => Int.cast_ne_zero.mpr s.leading) RootSample.root
  have hm (t : ℕ) : BitBound (fun _ : RootSample => (t : ℂ)) k :=
    BitBound.const (by simpa using isAlgebraic_algebraMap (A := ℂ) (t : ℚ))
  have hf (M : RootSample → MatZ) (hh : ∀ s i j, |M s i j| ≤ 2^s.k) :
      BitBound (fun s => frac (M s) s.u) k := by
    have hr (i : Fin 2) : BitBound (fun s => row (M s) s.u i) k := by
      have h (j : Fin 2) := BitBound.int (fun s => M s i j) (fun s => hh s i j)
      exact ((h 0).mul hu).add (h 1)
    exact (hr 0).div (hr 1)
  exact (((hm m).mul (hf RootSample.A RootSample.small_A)).sub
    ((hm n).mul (hf RootSample.B RootSample.small_B))).sub (BitBound.int _ RootSample.small_l)

/-- Separation uniform in both matrices, the integer shift and
either root of any quadratic within the same coefficient bound. -/
theorem quadratic_approximation_gap {R : ℂ}
    (ha : IsAlgebraic ℚ R) (hr : R ≠ 0) (hi : ∀ k : ℕ, 0 < k → R^k ≠ 1)
    (m n : ℕ) (F : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 0 < N → ∀ (A B : MatZ) (l a b c : ℤ) (u : ℂ),
      (∀ i j, |(A i j : ℝ)| ≤ F * (N : ℝ)^2) → (∀ i j, |(B i j : ℝ)| ≤ F * (N : ℝ)^2) →
      |(l : ℝ)| ≤ F * (N : ℝ)^2 → |(a : ℝ)| ≤ F * (N : ℝ)^2 →
      |(b : ℝ)| ≤ F * (N : ℝ)^2 → |(c : ℝ)| ≤ F * (N : ℝ)^2 →
      a ≠ 0 → a * u^2 + b * u + c = 0 →
      1 ≤ Ordinary.cost C N * ‖m * frac A u - n * frac B u - l - Complex.log R / turn‖ := by
  let γ := Complex.log R / turn
  have hR : Complex.exp (turn * γ) = R := by unfold γ; rw [mul_div_cancel₀ _ turn_ne, Complex.exp_log hr]
  obtain ⟨D, e, hβ⟩ := root_bits m n
  obtain ⟨r, hg⟩ := eventually_atTop.mp (RatioLog.separation (w := turn)
    Complex.exp_two_pi_mul_I turn_norm (hR.symm ▸ ha) (hR.symm ▸ powers_injective hr hi) D)
  obtain ⟨C, hC, h⟩ := budget (r + e + 2) F
  refine ⟨C, hC, fun N hN A B l a b c u hA hB hl ha' hb hc hn hu => ?_⟩
  obtain ⟨k, hk, hF, ht⟩ := h N hN
  have hz (z : ℤ) (hh : |(z : ℝ)| ≤ F * (N : ℝ)^2) : |z| ≤ 2^k := by exact_mod_cast hh.trans hF
  let s : RootSample := ⟨k, A, B, l, fun i j => hz _ (hA i j), fun i j => hz _ (hB i j), hz _ hl,
    u, a, b, c, hn, hu, hz _ ha', hz _ hb, hz _ hc⟩
  have he : e * (k + 1) ≤ k^2 := by
    nlinarith only [Nat.mul_le_mul_right (k + 1) (show e + 1 ≤ k by omega)]
  have hr' : r ≤ k^2 := (show r ≤ k by omega).trans (Nat.le_self_pow (by decide) k)
  have hgap := (hg (k^2) hr' _ ((hβ s).mono le_rfl he)).le
  rw [← one_div, div_le_iff₀ (b_pos _), mul_comm] at hgap
  have hsize : RatioLog.b ((k^2)^12) ≤ Ordinary.cost C N := by
    refine (b_mono ?_).trans ht
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by omega) (by decide)
  exact hgap.trans (mul_le_mul_of_nonneg_right hsize (norm_nonneg _))

end
end ZilberPink.Legendre.CM.TripleCusp

/-!
## A simultaneous cusp with one leading ratio of infinite order

The first match bounds the distance of a cusp lift to a quadratic
root. Transporting the second match to that root would approximate
the normalized logarithm of the second leading ratio.
-/

namespace ZilberPink.Legendre.CM.TripleCusp
open Coordinates.UpperCharts Ordinary TwoPoles
noncomputable section

private theorem exists_lift {w v : ℂ} (hw : Strip w) (hv : Strip v) {N : ℕ} (hN : 0 < N)
    (h : Correspondence N (Andre.j w) (Andre.j v)) : ∃ A, Lift w v N A := by
  obtain ⟨A, ha, he⟩ := (correspondence_iff_frac hN (zero_lt_one.trans_le hw.1)
    (zero_lt_one.trans_le hv.1)).mp h
  exact ⟨A, hw, hv, hN, ha, he⟩

private theorem transport {w p q : ℂ} {A D : MatZ} {H N : ℕ}
    (ha : Lift w p 1 A) (hd : Lift w q N D) (hn : N ≤ H) (k l : ℕ) (s : ℤ) (γ : ℂ)
    {u : ℂ} (hu : 1/2 ≤ u.im) :
    ‖(k:ℂ)*frac A u - l*frac D u - s - γ‖ ≤
      2*((k:ℝ)+l)*H*‖u-w‖ + ‖(k:ℂ)*p - l*q - s - γ‖ := by
  have hH : 1 ≤ H := hd.pos.trans_le hn
  rw [show (k:ℂ)*frac A u - l*frac D u - s - γ =
    k*(frac A u - p) - l*(frac D u - q) + (k*p - l*q - s - γ) by ring]
  refine (norm_add_le ..).trans (add_le_add_left ((norm_sub_le ..).trans ?_) _)
  rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast,
    show 2*((k:ℝ)+l)*H*‖u-w‖ = k*(2*H*‖u-w‖) + l*(2*H*‖u-w‖) by ring]
  exact add_le_add (mul_le_mul_of_nonneg_left ((ha.near hu).trans (by gcongr)) (by positivity))
    (mul_le_mul_of_nonneg_left ((hd.near hu).trans (by gcongr)) (by positivity))

private theorem half_bound {B t : ℝ} (hB : 2 ≤ B) (ht : 0 ≤ t) (h : B^3*t < 1) :
    B^2*t < 1/2 := by
  rw [lt_div_iff₀ (by norm_num : (0:ℝ) < 2)]
  exact (mul_le_mul_of_nonneg_left hB (mul_nonneg (sq_nonneg B) ht)).trans_lt (by
    rw [show B^2*t*B = B^3*t by ring]
    exact h)

/-- Uniform separation at three poles when the first limiting ratio
is one and the second has infinite order. -/
theorem mixed_gap {R : ℂ} (ha : IsAlgebraic ℚ R) (hr : R ≠ 0) (hi : ∀ k : ℕ, 0 < k → R^k ≠ 1)
    (m n k l : ℕ) (hn : 0 < n) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {x y z : ℂ} {M N : ℕ}, x ≠ 0 → y ≠ 0 → z ≠ 0 → 0 < M → 0 < N →
      Correspondence M x y → Correspondence N x z → ¬Correspondence (m*n) x y →
      1 ≤ cost C (max M N) *
        max (max ‖x⁻¹‖ ‖y⁻¹‖) (max ‖z⁻¹‖ (max ‖y^n/x^m-1‖ ‖z^l/x^k-R‖)) := by
  obtain ⟨t, ht, ht₀, ht'⟩ := Node.rational_cusp
  obtain ⟨δ₁, K, hδ₁, hK, hxy⟩ := cusp_log m n
  obtain ⟨δ₂, L, hδ₂, hL, hxz⟩ := cusp_log_general ht.analytic ht₀ ht' k l hr
  let δ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  let F := 5*((m:ℝ)+n+K) + L + 2*((k:ℝ)+l) + δ⁻¹
  have hF : 5 ≤ F ∧ K ≤ F ∧ 5*((m:ℝ)+n+K) ≤ F ∧ L ≤ F ∧ 2*((k:ℝ)+l) ≤ F ∧ δ⁻¹ ≤ F := by
    unfold F
    have h₁ : 0 ≤ (m:ℝ)+n := by positivity
    have h₂ : 0 ≤ (k:ℝ)+l := by positivity
    have h₃ := inv_pos.mpr hδ
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith only [hK, hL, h₁, h₂, h₃]
  obtain ⟨C, hC, hgap⟩ := quadratic_approximation_gap ha hr hi k l F
  let E := C + (|F|+2)
  refine ⟨(7:ℕ)*E, by unfold E; norm_num; linarith [abs_nonneg F], ?_⟩
  intro x y z M N hx hy hz hM hN h₁ h₂ hno
  let H := max M N
  have hMH : M ≤ H := le_max_left ..
  have hNH : N ≤ H := le_max_right ..
  have hH : 0 < H := hM.trans_le hMH
  have hH' : 1 ≤ (H:ℝ) := Nat.one_le_cast.mpr hH
  let B := cost E H
  have hb : B = cost C H * cost (|F|+2) H := cost_add ..
  have hCB : cost C H ≤ B := by
    rw [hb]
    exact le_mul_of_one_le_right (cost_pos _ _).le (one_le_cost (by positivity) _)
  have hFB : F*(H:ℝ)^2 ≤ B := by
    rw [hb]
    exact (square_le_cost F hH).trans (le_mul_of_one_le_left (cost_pos _ _).le (one_le_cost hC.le _))
  have hF₀ : 0 ≤ F := by linarith only [hF.1]
  have hFF : F ≤ F*(H:ℝ)^2 := le_mul_of_one_le_right hF₀ (one_le_pow₀ hH')
  have hB : 2 ≤ B := by linarith only [hF.1, hFF, hFB]
  have hB' : 1 ≤ B := by linarith
  let ε := max (max ‖x⁻¹‖ ‖y⁻¹‖) (max ‖z⁻¹‖ (max ‖y^n/x^m-1‖ ‖z^l/x^k-R‖))
  have hε : 0 ≤ ε := by unfold ε; positivity
  rw [cost_mul]
  change 1 ≤ B^7*ε
  by_contra! h
  have hs (i : ℕ) (hi : i ≤ 7) : B^i*ε < 1 :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hB' hi) hε).trans_lt h
  have hs' : B*ε < 1 := by simpa only [pow_one] using hs 1 (by decide)
  obtain ⟨h5, hKF, haF, hLF, hkl, hdF⟩ := hF
  have hd : ε ≤ δ := by
    have he := (mul_le_mul_of_nonneg_right ((hdF.trans hFF).trans hFB) hε).trans_lt hs'
    simpa [inv_mul_eq_div, div_le_one hδ] using he.le
  have he : ‖x⁻¹‖ ≤ ε := (le_max_left ..).trans (le_max_left ..)
  obtain ⟨w, v, hw, hv, hwi, hvi, hwr, hvr, s, hs₁, he₁⟩ := hxy hx hy he
    ((le_max_right ..).trans (le_max_left ..))
    (((le_max_left ..).trans (le_max_right ..)).trans (le_max_right ..)) (hd.trans (min_le_left ..))
  obtain ⟨p, q, hp, hq, hpi, hqi, hpr, hqr, r, hs₂, he₂, _⟩ := hxz hx hz he
    ((le_max_left ..).trans (le_max_right ..))
    (((le_max_right ..).trans (le_max_right ..)).trans (le_max_right ..)) (hd.trans (min_le_right ..))
  have hw' : Strip w := ⟨hwi, hwr⟩
  obtain ⟨A, hA⟩ := exists_lift hw' ⟨hvi, hvr⟩ hM (by rwa [hw, hv])
  obtain ⟨D, hD⟩ := exists_lift hw' ⟨hqi, hqr⟩ hN (by rwa [hw, hq])
  obtain ⟨P, hP⟩ := exists_lift hw' ⟨hpi, hpr⟩ (by decide : 0 < 1) (by
    rw [hp, ← hw]
    exact (correspondence_iff_frac (by decide : 0 < 1) (zero_lt_one.trans_le hwi)
      (zero_lt_one.trans_le hwi)).mpr ⟨1, by simp, by simp [frac, row]⟩)
  have hlin {G : ℝ} (hg : G ≤ F) : G*(H:ℝ) ≤ B :=
    (mul_le_mul hg (le_self_pow₀ hH' (by decide : 2 ≠ 0)) (by positivity) hF₀).trans hFB
  have hMε : (M:ℝ)*(K*ε) ≤ B*ε := by
    rw [← mul_assoc, mul_comm (M:ℝ)]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hMH) (by linarith)).trans (hlin hKF)) hε
  obtain ⟨a, b, c, u, ha', hsize, hu, hdist⟩ := hA.approx m n hn s hs₁ (by rwa [hw, hv])
    he₁ (hMε.trans_lt hs')
  have hclose : B^3*‖u-w‖ < 1 := by
    apply (sq_lt_sq₀ (by positivity) (by positivity)).mp
    calc
      _ = B^6*‖u-w‖^2 := by ring
      _ ≤ B^6*(B*ε) := mul_le_mul_of_nonneg_left (hdist.trans hMε) (by positivity)
      _ < _ := by rw [← mul_assoc, ← pow_succ, one_pow]; exact h
  have hsmall := half_bound hB (norm_nonneg _) hclose
  have hui : 1/2 ≤ u.im := by
    have hd' := (le_mul_of_one_le_left (norm_nonneg (u-w)) (one_le_pow₀ hB' (n:=2))).trans_lt hsmall
    have hu' := Complex.im_le_norm (w-u)
    rw [Complex.sub_im, norm_sub_rev] at hu'
    linarith only [hwi, hd', hu']
  have hquad {G : ℝ} {j : ℕ} (hg : G ≤ F) (hj : j ≤ H) : G*(j:ℝ)^2 ≤ F*(H:ℝ)^2 := by gcongr
  have hcoeff := hsize.trans (hquad haF hMH)
  rw [max_le_iff, max_le_iff] at hcoeff
  have hg := hgap H hH P D r a b c u
    (fun i j => (hP.matrix i j).trans (hquad h5 hH))
    (fun i j => (hD.matrix i j).trans (hquad h5 hNH))
    ((hs₂.trans hLF).trans hFF) hcoeff.1 hcoeff.2.1 hcoeff.2.2 ha' hu
  let γ := Complex.log R / Node.κ
  have herr : ‖(k:ℂ)*frac P u - l*frac D u - r - γ‖ ≤ B*‖u-w‖ + B*ε :=
    (transport hP hD hNH k l r γ hui).trans (add_le_add
      (mul_le_mul_of_nonneg_right (hlin hkl) (norm_nonneg _))
      (he₂.trans (mul_le_mul_of_nonneg_right ((hLF.trans hFF).trans hFB) hε)))
  have hh := hg.trans (mul_le_mul hCB herr (norm_nonneg _) (by positivity))
  rw [show B*(B*‖u-w‖+B*ε) = B^2*‖u-w‖+B^2*ε by ring] at hh
  linarith only [hh, hsmall, half_bound hB hε (hs 3 (by decide))]

end
end ZilberPink.Legendre.CM.TripleCusp

/-!
## Finite places at two simultaneous cusps

If the ratio of two powers has limit one, a single matched pair suffices.
A nontrivial torsion discrepancy in Tate parameters is at least the local
norm of the determinant. This controls denominators at every prime.
-/

namespace ZilberPink.Legendre.CM.Tate

open IsUltrametricDist Node.HeckeTarget
open private norm_power_sub norm_exponent nome nome_spec nome_error nome_power
  from ZilberPink.BoundaryMatch.LocalBounds
noncomputable section

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

private theorem unit_norm {w : K} (h : ‖w - 1‖ < 1) : ‖w‖ = 1 := by
  rw [← sub_add_cancel w 1, norm_add_eq_max_of_norm_ne_norm (by simpa using h.ne),
    norm_one, max_eq_right h.le]

private theorem ratio_near_one {x y z : K} {ε : ℝ} (hε : ε ≤ 1)
    (hx : ‖x - 1‖ < ε) (hy : ‖y - 1‖ < ε) (hz : ‖z - 1‖ < ε) (m n : ℕ) :
    ‖x * y^m / z^n - 1‖ < ε := by
  have hy' := unit_norm (hy.trans_le hε)
  have hz' := unit_norm (hz.trans_le hε)
  have hn : z^n ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mp (hz'.trans_ne one_ne_zero))
  rw [← div_self hn, ← sub_div, norm_div, norm_pow, hz', one_pow, div_one,
    show x * y^m - z^n = (x - 1) * y^m + (y^m - 1) + (-(z^n - 1)) by ring]
  apply (norm_add_le_max _ _).trans_lt
  rw [norm_neg]
  refine max_lt ((norm_add_le_max _ _).trans_lt ?_) ((norm_power_sub hz' n).trans_lt hz)
  rw [norm_mul, norm_pow, hy', one_pow, mul_one]
  exact max_lt hx ((norm_power_sub hy' m).trans_lt hy)

omit [IsUltrametricDist K] in
private theorem power_torsion {u v : K} {a d m n : ℕ} (hu : u ≠ 0) (hu' : ‖u‖ < 1)
    (hv : v ≠ 0) (h : u^a = v^d) (he : ‖u^m / v^n‖ = 1) : (u^m / v^n)^d = 1 := by
  have he' : ‖u‖^m = ‖v‖^n := by
    rw [norm_div, norm_pow, norm_pow, div_eq_one_iff_eq (pow_ne_zero _ (norm_ne_zero_iff.mpr hv))] at he
    exact he
  have ht : m*d = a*n := by
    apply (pow_right_strictAnti₀ (norm_pos_iff.mpr hu) hu').injective
    change ‖u‖^(m*d) = ‖u‖^(a*n)
    have ha : ‖u‖^a = ‖v‖^d := by rw [← norm_pow, ← norm_pow, h]
    rw [pow_mul, pow_mul, he', ha, ← pow_mul, ← pow_mul, mul_comm]
  rw [div_pow, ← pow_mul, ht, pow_mul, h, ← pow_mul, ← pow_mul, mul_comm d n,
    div_self (pow_ne_zero _ hv)]

variable [CompleteSpace K] [IsAlgClosed K] (τ : Coeff →+* K)

/-- At any finite place one of the three cusp errors is at least the
norm of the matching determinant, unless the fixed correspondence holds. -/
theorem unity_pole_gap {m n N : ℕ} (hm : 0 < m) (hn : 0 < n) (hN : 0 < N)
    {x y : Coeff} (hx : x ≠ 0) (hy : y ≠ 0) (h : Correspondence N (x : ℂ) y)
    (he : ¬Correspondence (m*n) (x : ℂ) y) :
    ‖(N : K)‖ ≤ ‖τ x⁻¹‖ ∨ ‖(N : K)‖ ≤ ‖τ y⁻¹‖ ∨ ‖(N : K)‖ ≤ ‖τ (y^n / x^m - 1)‖ := by
  by_contra! H
  obtain ⟨hx', hy', hr⟩ := H
  rw [map_inv₀] at hx' hy'
  rw [map_sub, map_one, map_div₀, map_pow, map_pow] at hr
  have hNx := norm_natCast_le_one K N
  have hX : 1 < ‖τ x‖ := (inv_lt_one₀ (norm_pos_iff.mpr ((map_ne_zero τ).mpr hx))).mp
    ((norm_inv _).symm.trans_lt (hx'.trans_le hNx))
  have hY : 1 < ‖τ y‖ := (inv_lt_one₀ (norm_pos_iff.mpr ((map_ne_zero τ).mpr hy))).mp
    ((norm_inv _).symm.trans_lt (hy'.trans_le hNx))
  let u := nome τ (τ x)
  let v := nome τ (τ y)
  have hu := nome_spec τ hX
  have hv := nome_spec τ hY
  obtain ⟨a, d, had, ha⟩ := (nome_power τ x y hX hY N hN).mp h
  have hi : u^m / v^n = ((τ y)^n / (τ x)^m) * (τ x * u)^m / (τ y * v)^n := by
    rw [mul_pow, mul_pow]
    field_simp [(map_ne_zero τ).mpr hx, (map_ne_zero τ).mpr hy]
  have hg : ‖u^m / v^n - 1‖ < ‖(N : K)‖ := by
    rw [hi]
    exact ratio_near_one hNx hr ((nome_error τ hX).trans_lt hx') ((nome_error τ hY).trans_lt hy') m n
  have hunit := unit_norm (hg.trans_le hNx)
  have htor : (u^m / v^n)^N = 1 := by
    rw [← had, mul_comm a d, pow_mul, power_torsion hu.1 hu.2.1 hv.1 ha hunit, one_pow]
  have hne : u^m / v^n ≠ 1 := by
    intro h₁
    exact he ((nome_power τ x y hX hY _ (Nat.mul_pos hm hn)).mpr
      ⟨m, n, rfl, (div_eq_one_iff_eq (pow_ne_zero _ hv.1)).mp h₁⟩)
  exact (norm_exponent hunit hne htor).not_gt hg

end
end ZilberPink.Legendre.CM.Tate

namespace ZilberPink.Legendre.CM.PoleLimits

open Node.HeckeTarget IncidenceCount
open private bounded from ZilberPink.PlaneCurves.Fibers
noncomputable section

/-- Keep the dependence on the varying gap denominator explicit. -/
private theorem Fiber.gap_mem_pow (F : Fiber) :
    ∃ D : ℕ, 0 < D ∧ ∀ (V : ValuationSubring ℂ) {t y : ℂ} {N : ℕ}, F.On t y →
      (∀ i, GapBound V N y (F.a i)) → (↑(D * N^F.m) : ℂ) * t ∈ V := by
  obtain ⟨D, _, hD, _, hd, _⟩ := bounded F.Q
  refine ⟨D, hD, fun V {t y N} hf hg => ?_⟩
  by_cases ht : t ∈ V
  · exact V.toSubring.mul_mem (natCast_mem _ _) ht
  have aux (s : ℂ) (hs : s ∈ V) (hsy : s*y ∈ V) (v : Fin F.m → ℂ)
      (hv : ∀ i, v i ∈ V) (he : ∀ i, (s * (y - F.a i)) * v i = (N : ℂ)) :
      (↑(D * N^F.m) : ℂ) * t ∈ V := by
    have h := hd V ![t⁻¹, s*y, s] (by
      intro i
      fin_cases i
      · exact (V.mem_or_inv_mem t).resolve_left ht
      · exact hsy
      exact hs)
    rw [← hf (fun e => ht (e.symm ▸ V.zero_mem)), ← mul_assoc] at h
    have hprod : (∏ i, s * (y - F.a i)) * (∏ i, v i) = (N : ℂ)^F.m := by
      rw [← Finset.prod_mul_distrib]
      simp [he]
    rw [Nat.cast_mul, Nat.cast_pow, mul_right_comm, ← hprod, ← mul_assoc]
    exact V.toSubring.mul_mem h (V.toSubring.prod_mem (fun i _ => hv i))
  by_cases hy : y ∈ V
  · refine aux 1 V.one_mem (by rwa [one_mul]) _ (fun i => (hg i).2) ?_
    intro i
    field_simp [(hg i).1.1]
  have hy' : y ≠ 0 := fun e => hy (e.symm ▸ V.zero_mem)
  refine aux y⁻¹ ((V.mem_or_inv_mem y).resolve_left hy)
    (by rw [inv_mul_cancel₀ hy']; exact V.one_mem) _ (fun i => (hg i).1.2) ?_
  intro i
  field_simp [(hg i).1.1]

private theorem gap_of_norm (p : ℕ) [Fact p.Prime] (y b : Coeff) {N : ℕ} (hN : 0 < N)
    (hb : (b : ℂ) ∈ finitePrime p) (h : ‖(N : ℂ_[p])‖ ≤ ‖padicEmbedding p (y - b)‖) :
    GapBound (finitePrime p) N y b := by
  have hp := (norm_pos_iff.mpr (Nat.cast_ne_zero.mpr hN.ne')).trans_le h
  have hne : (y : ℂ) - b ≠ 0 := by
    intro he
    have : y = b := Subtype.ext (sub_eq_zero.mp he)
    simp [this] at hp
  have hv : (N : ℂ) * ((y : ℂ) - b)⁻¹ ∈ finitePrime p := by
    apply (mem_finitePrime p ((N : Coeff) * (y - b)⁻¹)).mpr
    rw [map_mul, map_natCast, map_inv₀, norm_mul, norm_inv, ← div_eq_mul_inv, div_le_one hp]
    exact h
  refine ⟨⟨hne, ?_⟩, hv⟩
  rw [show (N : ℂ) * (y / (y - b)) =
    N + (b : ℂ) * (N * ((y : ℂ) - b)⁻¹) by field_simp; ring]
  exact (finitePrime p).toSubring.add_mem (natCast_mem _ _) ((finitePrime p).toSubring.mul_mem hb hv)

private theorem gap_at_conjugate {m n N : ℕ} (hm : 0 < m) (hn : 0 < n) (hN : 0 < N)
    {x y : ℂ} (ha : IsAlgebraic ℚ x) (hb : IsAlgebraic ℚ y) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : Correspondence N x y) (he : ¬Correspondence (m*n) x y)
    (p : ℕ) [Fact p.Prime] (σ : ℂ ≃+* ℂ) :
    let V := (finitePrime p).comap σ.toRingHom
    GapBound V N x⁻¹ 0 ∨ GapBound V N y⁻¹ 0 ∨ GapBound V N (y^n / x^m) 1 := by
  let u := conjA σ ha
  let v := conjA σ hb
  have hu : u ≠ 0 := fun e => (map_ne_zero σ).mpr hx (congrArg Subtype.val e)
  have hv : v ≠ 0 := fun e => (map_ne_zero σ).mpr hy (congrArg Subtype.val e)
  have h' : ¬Correspondence (m*n) (u : ℂ) v :=
    mt (correspondence_map_iff (Nat.mul_pos hm hn) σ x y).mp he
  rcases Tate.unity_pole_gap (padicEmbedding p) hm hn hN hu hv (h.map hN σ) h' with h₁ | h₂ | h₃
  · refine .inl (GapBound.comap σ ?_)
    rw [map_inv₀, map_zero]
    exact gap_of_norm p u⁻¹ 0 hN (finitePrime p).zero_mem (by simpa only [sub_zero] using h₁)
  · refine .inr (.inl (GapBound.comap σ ?_))
    rw [map_inv₀, map_zero]
    exact gap_of_norm p v⁻¹ 0 hN (finitePrime p).zero_mem (by simpa only [sub_zero] using h₂)
  refine .inr (.inr (GapBound.comap σ ?_))
  rw [map_div₀, map_pow, map_pow, map_one]
  exact gap_of_norm p (v^n / u^m) 1 hN (finitePrime p).one_mem h₃

/-- A bound at all complex conjugates supplies the algebraicity required
by the finite-place estimate. -/
theorem algebraic_of_bounded_conjugates {t : ℂ} {B : ℝ} (h : ∀ σ : ℂ ≃+* ℂ, ‖σ t‖ ≤ B) :
    IsAlgebraic ℚ t := by
  by_contra ht
  obtain ⟨σ, hσ⟩ := exists_complex_algAut_translate (show Transcendental ℚ t from ht)
  have he (n : ℕ) : (σ ^ n) t = t + (n : ℂ) := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, AlgEquiv.mul_apply, hσ, map_add, map_one, ih, Nat.cast_succ, add_assoc]
  obtain ⟨n, hn⟩ := exists_nat_gt (B - t.re)
  have hb : ‖(σ ^ n) t‖ ≤ B := h (σ ^ n).toRingEquiv
  rw [he] at hb
  have := (Complex.re_le_norm _).trans hb
  rw [Complex.add_re, Complex.natCast_re] at this
  linarith

/-- Clear an algebraic pole parameter at a simultaneous cusp with unit
leading ratio. Only the correspondence of determinant `m*n` is excluded. -/
theorem Fiber.denominator_unity (X Y R : Fiber) {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hX : ∀ i, X.a i = 0) (hY : ∀ i, Y.a i = 0) (hR : ∀ i, R.a i = 1) :
    ∃ D k : ℕ, 0 < D ∧ ∀ {t x y : ℂ} {N : ℕ}, IsAlgebraic ℚ t → 0 < N → x ≠ 0 → y ≠ 0 →
      X.On t x⁻¹ → Y.On t y⁻¹ → R.On t (y^n / x^m) → Correspondence N x y →
      ¬Correspondence (m*n) x y → IsIntegral ℤ ((↑(D * N^k) : ℂ) * t) := by
  obtain ⟨A, hA, ha⟩ := X.gap_mem_pow
  obtain ⟨B, hB, hb⟩ := Y.gap_mem_pow
  obtain ⟨C, hC, hc⟩ := R.gap_mem_pow
  obtain ⟨S, hS, hs⟩ := X.algebraic_off (fun i => by rw [hX i]; exact isAlgebraic_zero)
  obtain ⟨T, hT, ht⟩ := Y.algebraic_off (fun i => by rw [hY i]; exact isAlgebraic_zero)
  obtain ⟨D, hD, hd⟩ := clear_finite (hS.union hT)
  let k := max X.m (max Y.m R.m)
  refine ⟨D * (A * (B*C)), k, by positivity, ?_⟩
  intro t x y N ht' hN hx hy hxt hyt hrt h he
  by_cases hh : t ∈ S ∪ T
  · exact cleared_dvd (hd t hh ht') ((dvd_mul_right D _).trans (dvd_mul_right ..))
  have hx' : IsAlgebraic ℚ x := by
    simpa using (hs (fun hi => hh (.inl hi)) ht' hxt).isIntegral.inv.isAlgebraic
  have hy' : IsAlgebraic ℚ y := by
    simpa using (ht (fun hi => hh (.inr hi)) ht' hyt).isIntegral.inv.isAlgebraic
  apply integral_denominator ht'
  intro p hp σ
  let V := (finitePrime p).comap σ.toRingHom
  have aux {d e : ℕ} (hde : (↑(d * N^e) : ℂ) * t ∈ V) (hf : d ∣ A * (B*C)) (hg : e ≤ k) :
      (↑(D * (A * (B*C)) * N^k) : ℂ) * t ∈ V :=
    mem_denom_mul hde (mul_dvd_mul (hf.trans (dvd_mul_left ..)) (pow_dvd_pow N hg))
  rcases gap_at_conjugate hm hn hN hx' hy' hx hy h he p σ with h₁ | h₂ | h₃
  · exact aux (ha V hxt (fun i => by rwa [hX i])) (dvd_mul_right ..) (le_max_left ..)
  · exact aux (hb V hyt (fun i => by rwa [hY i]))
      ((dvd_mul_right B C).trans (dvd_mul_left ..)) ((le_max_left ..).trans (le_max_right ..))
  exact aux (hc V hrt (fun i => by rwa [hR i]))
    ((dvd_mul_left C B).trans (dvd_mul_left ..)) ((le_max_right ..).trans (le_max_right ..))

end
end ZilberPink.Legendre.CM.PoleLimits

/-!
## Three poles with two different types of leading coefficient

One power ratio tends to one and another to a nonzero number of infinite
multiplicative order. A parameter with finite fibers detects five limits
at once. Its denominator grows at most polynomially in the first degree.
At the infinite places the larger of the two degrees controls the bound.
-/

namespace ZilberPink.Legendre.CM.TripleCusp

open Set PoleLimits IncidenceCount Ordinary
open private cost_le fiber_bound from ZilberPink.BoundaryMatch.SharedPole
noncomputable section

private theorem orbit_bound {R : ℂ} (ha : IsAlgebraic ℚ R)
    (hr : R ≠ 0) (hi : ∀ s : ℕ, 0 < s → R^s ≠ 1) {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (k l : ℕ) {X Y Z U V : Fiber} (hX : ∀ i, X.a i = 0) (hY : ∀ i, Y.a i = 0)
    (hZ : ∀ i, Z.a i = 0) (hU : ∀ i, U.a i = 1) (hV : ∀ i, V.a i = R) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {t x y z : ℂ} {M N : ℕ}, x ≠ 0 → y ≠ 0 → z ≠ 0 → 0 < M → 0 < N →
      Correspondence M x y → Correspondence N x z → ¬Correspondence (m*n) x y →
      X.On t x⁻¹ → Y.On t y⁻¹ → Z.On t z⁻¹ → U.On t (y^n/x^m) → V.On t (z^l/x^k) →
      ∀ σ : ℂ ≃+* ℂ, ‖σ t‖ ≤ cost C (max M N) := by
  let S := range (fun σ : ℂ ≃+* ℂ => σ R)
  have : Finite S := (finite_conjugates ha).to_subtype
  have hp (p : S) : IsAlgebraic ℚ p.val ∧ p.val ≠ 0 ∧ ∀ s : ℕ, 0 < s → p.val^s ≠ 1 := by
    obtain ⟨σ, he⟩ := p.property
    rw [←he]
    refine ⟨ha.algHom σ.toRingHom.toRatAlgHom, (map_ne_zero σ).mpr hr, fun s hs => ?_⟩
    simpa using σ.injective.ne (hi s hs)
  choose A hA hgap using fun p : S => mixed_gap (hp p).1 (hp p).2.1 (hp p).2.2 m n k l hn
  obtain ⟨B, hB⟩ := Finite.exists_le A
  have hB' : 1 ≤ B := (hA ⟨R, RingEquiv.refl ℂ, rfl⟩).trans (hB _)
  obtain ⟨Cx, hx, fx⟩ := fiber_bound isAlgebraic_zero X hX hB'
  obtain ⟨Cy, _, fy⟩ := fiber_bound isAlgebraic_zero Y hY hB'
  obtain ⟨Cz, _, fz⟩ := fiber_bound isAlgebraic_zero Z hZ hB'
  obtain ⟨Cu, _, fu⟩ := fiber_bound isAlgebraic_one U hU hB'
  obtain ⟨Cv, _, fv⟩ := fiber_bound ha V hV hB'
  refine ⟨max (max Cx Cy) (max Cz (max Cu Cv)), hx.trans ((le_max_left ..).trans (le_max_left ..)), ?_⟩
  intro t x y z M N h₁ h₂ h₃ hM hN ex ey exc xt yt zt ut vt σ
  let p : S := ⟨σ R, σ, rfl⟩
  have hg := hgap p ((map_ne_zero σ).mpr h₁) ((map_ne_zero σ).mpr h₂) ((map_ne_zero σ).mpr h₃)
    hM hN (ex.map hM σ) (ey.map hN σ) (fun h => exc (by simpa using h.map (mul_pos hm hn) σ.symm))
  have hg' := hg.trans (mul_le_mul_of_nonneg_right (cost_le (hB p) _) (by positivity))
  have hl : 0 < max M N := hM.trans_le (le_max_left ..)
  have hc : 0 ≤ cost B (max M N) := (Real.exp_pos _).le
  simp only [mul_max_of_nonneg _ _ hc, le_max_iff] at hg'
  rcases hg' with (h | h) | (h | h | h)
  · exact (fx σ hl xt (by simpa using h)).trans (cost_le (by simp) _)
  · exact (fy σ hl yt (by simpa using h)).trans (cost_le (by simp) _)
  · exact (fz σ hl zt (by simpa using h)).trans (cost_le (by simp) _)
  · exact (fu σ hl ut (by simpa using h)).trans (cost_le (by simp) _)
  exact (fv σ hl vt (by simpa [p] using h)).trans (cost_le (by simp) _)

private theorem algebraic_of_bounded_orbit {t : ℂ} {B : ℝ}
    (h : ∀ σ : ℂ ≃+* ℂ, ‖σ t‖ ≤ B) : IsAlgebraic ℚ t := by
  by_contra ha
  obtain ⟨σ, he⟩ := exists_complex_algAut_translate (show Transcendental ℚ t from ha)
  have hn (n : ℕ) : (σ ^ n) t = t + (n : ℂ) := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, AlgEquiv.mul_apply, he, map_add, map_one, ih, Nat.cast_succ, add_assoc]
  obtain ⟨n, hbig⟩ := exists_nat_gt (B + ‖t‖)
  have hh : ‖(σ ^ n) t‖ ≤ B := h (σ ^ n).toRingEquiv
  rw [hn] at hh
  have hd := norm_sub_le (t + (n : ℂ)) t
  rw [add_sub_cancel_left, Complex.norm_natCast] at hd
  exact hbig.not_ge (hd.trans (add_le_add_left hh _))

open Precision.LineApprox in
private theorem parameter_bound {R : ℂ} (ha : IsAlgebraic ℚ R)
    (hr : R ≠ 0) (hi : ∀ s : ℕ, 0 < s → R^s ≠ 1) {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (k l : ℕ) {X Y Z U V : Fiber} (hX : ∀ i, X.a i = 0) (hY : ∀ i, Y.a i = 0)
    (hZ : ∀ i, Z.a i = 0) (hU : ∀ i, U.a i = 1) (hV : ∀ i, V.a i = R) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {t x y z : ℂ} {M N : ℕ}, x ≠ 0 → y ≠ 0 → z ≠ 0 → 0 < M → 0 < N →
      Correspondence M x y → Correspondence N x z → ¬Correspondence (m*n) x y →
      X.On t x⁻¹ → Y.On t y⁻¹ → Z.On t z⁻¹ → U.On t (y^n/x^m) → V.On t (z^l/x^k) →
      IsAlgebraic ℚ t ∧ ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (w : K), (w:ℂ) = t →
        absoluteHeight w ≤ A * (1 + Real.log ((max M N : ℕ):ℝ))^72 := by
  obtain ⟨C, hC, hbound⟩ := orbit_bound ha hr hi hm hn k l hX hY hZ hU hV
  obtain ⟨D, d, hD, hden⟩ := Fiber.denominator_unity X Y U hm hn hX hY hU
  have hD' : 0 ≤ Real.log (D : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hD)
  refine ⟨Real.log D + d + C, by positivity, ?_⟩
  intro t x y z M N hx hy hz hM hN ex ey exc xt yt zt ut vt
  have hb := hbound hx hy hz hM hN ex ey exc xt yt zt ut vt
  have ht := algebraic_of_bounded_orbit hb
  refine ⟨ht, fun K _ w hw => ?_⟩
  have hd := hden ht hM hx hy xt yt ut ex exc
  rw [←hw] at hd hb
  let L := 1 + Real.log ((max M N : ℕ) : ℝ)
  have hL : 1 ≤ L := le_add_of_nonneg_right (Real.log_nonneg (Nat.one_le_cast.mpr (hM.trans_le (le_max_left ..))))
  have hm' : Real.log (M:ℝ) ≤ L := (Real.log_le_log (by positivity)
    (Nat.cast_le.mpr (le_max_left M N))).trans (le_add_of_nonneg_left zero_le_one)
  have hL' : L ≤ L^72 := by simpa using pow_le_pow_right₀ hL (show 1 ≤ 72 by decide)
  refine (height_of_orbit K w (mul_pos hD (pow_pos hM _)) hd (by positivity : 0 ≤ C * L^72) hb).trans ?_
  rw [Nat.cast_mul, Nat.cast_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow, add_mul, add_mul]
  exact add_le_add_left (add_le_add (le_mul_of_one_le_right hD' (hL.trans hL'))
    (mul_le_mul_of_nonneg_left (hm'.trans hL') (by positivity))) _

end
end ZilberPink.Legendre.CM.TripleCusp

namespace ZilberPink.Legendre.ModularValuation

open Set Coordinates Factors DisjointCusp TriangleCusp AffineLine ModelObj IncidenceCount Filter
open ConjugateCount CM.PoleLimits CM.Node.HeckeTarget
open scoped Topology
open private extend_parameter from ZilberPink.BoundaryMatch.Finiteness
open private finite_of_two_indices from ZilberPink.BoundaryMatch.SharedPole
open private open_at_contact from ZilberPink.BoundaryMatch.DoublePole
open private exists_detector from ZilberPink.PoleCurve.Parameter
noncomputable section

/-- At one simultaneous pole a power ratio tends to one and another
has nonzero limit of infinite order. If the first limit is a root of
unity, take both powers to a multiple of its order. -/
def MixedPole {d : ℕ} (Y : Subvariety (power d).X) (i j u : Fin d) : Prop :=
  ∃ (f : Filter (power d).X) (R : ℂ) (m n k l : ℕ), f.NeBot ∧
    (∀ᶠ p in f, p ∈ (Y : Set (power d).X)) ∧ 0 < m ∧ 0 < n ∧ 0 < k ∧ 0 < l ∧
    Tendsto (fun p => ‖invariant p i‖) f atTop ∧ Tendsto (fun p => ‖invariant p j‖) f atTop ∧
    Tendsto (fun p => ‖invariant p u‖) f atTop ∧
    Tendsto (fun p => invariant p j ^ n / invariant p i ^ m) f (𝓝 1) ∧
    Tendsto (fun p => invariant p u ^ l / invariant p i ^ k) f (𝓝 R) ∧
    R ≠ 0 ∧ ∀ s : ℕ, 0 < s → R^s ≠ 1

private theorem MixedPole.parameter {d : ℕ} {Y : Subvariety (power d).X} {i j u : Fin d}
    (h : MixedPole Y i j u) (hd : sdim Y ≤ 1) (hmv : ¬ ConstantSlot Y u)
    (ha : Chow.DefinedOverAlgebraics (power d).M.chow (Y : Set (power d).X)) :
    ∃ (R : ℂ) (m n k l : ℕ) (t : (power d).X → ℂ) (X W Z U V : Fiber),
      IsAlgebraic ℚ R ∧ R ≠ 0 ∧ (∀ s : ℕ, 0 < s → R^s ≠ 1) ∧ 0 < m ∧ 0 < n ∧
      (∀ w, {p ∈ (Y : Set (power d).X) | t p = w}.Finite) ∧
      (∀ a, X.a a = 0) ∧ (∀ a, W.a a = 0) ∧ (∀ a, Z.a a = 0) ∧
      (∀ a, U.a a = 1) ∧ (∀ a, V.a a = R) ∧
      ∀ p ∈ (Y : Set (power d).X), t p ≠ 0 →
        invariant p i ≠ 0 ∧ invariant p j ≠ 0 ∧ invariant p u ≠ 0 ∧
        X.On (t p) (invariant p i)⁻¹ ∧ W.On (t p) (invariant p j)⁻¹ ∧ Z.On (t p) (invariant p u)⁻¹ ∧
        U.On (t p) (invariant p j ^ n / invariant p i ^ m) ∧
        V.On (t p) (invariant p u ^ l / invariant p i ^ k) := by
  obtain ⟨f, R, m, n, k, l, hne, hy, hm, hn, _, _, hi, hj, hu, h₁, h₂, hR, hr⟩ := h
  letI := hne
  obtain ⟨T, ht, hi', hj', hu'⟩ := open_at_contact hd hmv isAlgebraic_zero ha hy hi hj
  let g := comap T.val f
  have : g.NeBot := ht
  have hg : Tendsto T.val g f := tendsto_comap
  have hd' := T.dimension.le.trans hd
  let a (r : Fin d) (p : T.obj.X) := invariant (T.val p) r
  have hf (r : Fin d) : Scalar T.stable (a r) := by
    have h : Scalar (DisjointCusp.stable d) (fun x => invariant x r) :=
      ⟨regular_jMap.comp (origin.slot_regular line d r), fun σ x => invariant_act σ x r⟩
    exact h.restrict T
  have hv (r : Fin d) (b c : ℕ) : Scalar T.stable (fun p => a r p ^ c / a i p ^ b) := by
    simpa only [div_eq_mul_inv] using ((hf r).pow c).mul (((hf i).pow b).inv (fun p => pow_ne_zero _ (hi' p)))
  have hinv {r : Fin d} (h : Tendsto (fun p => ‖invariant p r‖) f atTop) :
      Tendsto (fun p => (a r p)⁻¹) g (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [a, norm_inv, Function.comp_def] using tendsto_inv_atTop_zero.comp (h.comp hg)
  have hs := (hf i).inv hi'
  have hpos (p) : (a i p)⁻¹ ≠ 0 := inv_ne_zero (hi' p)
  have hA := hs.limit_alg (hv u k l) hd' hpos (hinv hi) (h₂.comp hg)
  let b : Coeff := ⟨R, mem_algebraicClosure_iff.mpr hA⟩
  obtain ⟨q, hq, hq'⟩ := compress hd' hs ((hf j).inv hj') ((hf u).inv hu') hpos 0 0
  obtain ⟨r, hr', hr''⟩ := compress hd' hs (hv j m n) (hv u k l) hpos 1 b
  obtain ⟨v, hv', hv''⟩ := compress hd' hs hq hr' hpos 0 0
  have hv₀ := (hv'' g (hinv hi)).mpr
    ⟨(hq' g (hinv hi)).mpr ⟨hinv hj, hinv hu⟩, (hr'' g (hinv hi)).mpr ⟨h₁.comp hg, h₂.comp hg⟩⟩
  obtain ⟨s, hfin, hdet⟩ := exists_detector hd' hs hv' hpos (hinv hi) hv₀
  obtain ⟨X, hX, hX'⟩ := hdet _ hs 0 (fun _ _ h _ => h)
  obtain ⟨W, hW, hW'⟩ := hdet _ ((hf j).inv hj') 0
    (fun t _ h e => ((hq' t h).mp ((hv'' t h).mp e).1).1)
  obtain ⟨Z, hZ, hZ'⟩ := hdet _ ((hf u).inv hu') 0
    (fun t _ h e => ((hq' t h).mp ((hv'' t h).mp e).1).2)
  obtain ⟨U, hU, hU'⟩ := hdet _ (hv j m n) 1
    (fun t _ h e => ((hr'' t h).mp ((hv'' t h).mp e).2).1)
  obtain ⟨V, hV, hV'⟩ := hdet _ (hv u k l) b
    (fun t _ h e => ((hr'' t h).mp ((hv'' t h).mp e).2).2)
  obtain ⟨t, ht', he⟩ := extend_parameter T hd s hfin
  refine ⟨R, m, n, k, l, t, X, W, Z, U, V, hA, hR, hr, hm, hn, ht', hX, hW, hZ, hU, hV, ?_⟩
  intro p hp htp
  obtain ⟨x, rfl, eq⟩ := (he p hp).resolve_left htp
  rw [eq]
  exact ⟨hi' x, hj' x, hu' x, hX' x, hW' x, hZ' x, hU' x, hV' x⟩

/-- One mixed pole suffices for all optima on a complex curve of
Legendre triples. Neither the curve nor the stated limit needs to
be defined over the algebraic numbers. -/
theorem MixedPole.finite_triple
    {Y : Subvariety (power 3).X} {i j u : Fin 3}
    (h : MixedPole Y i j u) (hd : sdim Y ≤ 1) (hij : i ≠ j) :
    (optima (TriangleCusp.joint 3).V.data.e (inside (Y : Set (power 3).X))).Finite := by
  by_cases ha : Chow.DefinedOverAlgebraics (power 3).M.chow (Y : Set (power 3).X)
  swap
  · exact cube_finite_nonarithmetic Y ha
  apply finite_triple_of_ordinary hd
  intro _ hr hmove
  obtain ⟨R, m, n, k, l, t, X, W, Z, U, V, hA, hR, hI, hm, hn, hf, hX, hW, hZ, hU, hV, he⟩ :=
    h.parameter hd (hmove u) ha
  obtain ⟨P, hP, hp⟩ := W.auxiliary_relation hW
  obtain ⟨C, hC, hbound⟩ := CM.TripleCusp.parameter_bound hA hR hI hm hn k l hX hW hZ hU hV
  let E := {p ∈ (Y : Set (power 3).X) | t p = 0 ∨ CM.Correspondence (m*n) (invariant p i) (invariant p j)}
  have hE : E.Finite := by
    apply ((hf 0).union (bounded_matches hd hij hr (m*n))).subset
    rintro p ⟨hy, ht | hm'⟩
    · exact .inl ⟨hy, ht⟩
    exact .inr ⟨hy, m*n, mul_pos hm hn, le_rfl, hm'⟩
  let S := ordinaryTriples Y \ E
  have hS : S ⊆ DisjointCusp.below (TriangleCusp.joint 3).V Y :=
    fun _ hx => ordinaryTriples_subset hd hr hx.1
  have hnz (p) (h : p ∈ S) : t p ≠ 0 := fun ht => h.2 ⟨h.1.1, .inl ht⟩
  have hb (p) (h : p ∈ S) {M N : ℕ} (hM : 0 < M) (hN : 0 < N)
      (e₁ : CM.Correspondence M (invariant p i) (invariant p j))
      (e₂ : CM.Correspondence N (invariant p i) (invariant p u)) :
      IsAlgebraic ℚ (t p) ∧ ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (w : K), (w:ℂ) = t p →
        Precision.LineApprox.absoluteHeight w ≤ C * (1 + Real.log ((max M N : ℕ):ℝ))^72 := by
    obtain ⟨hx, hy, hz, xt, yt, zt, ut, vt⟩ := he p h.1.1 (hnz p h)
    exact hbound hx hy hz hM hN e₁ e₂ (fun e => h.2 ⟨h.1.1, .inr e⟩) xt yt zt ut vt
  have hfin : S.Finite := by
    refine finite_of_two_indices hd (hmove j) hS t
      (fun w => (hf w).subset (fun _ h => ⟨h.1.1.1, h.2⟩)) hP ?_
      (fun _ h => h.1.2.2 i j) (fun _ h => h.1.2.2 i u) ?_ hC 72
      (fun p h _ _ hM hN e₁ e₂ => (hb p h hM hN e₁ e₂).2)
    · intro p h
      obtain ⟨_, hy, _, _, yt, _⟩ := he p h.1.1 (hnz p h)
      exact hp hy (hnz p h) yt
    intro p h
    obtain ⟨M, hM, e₁⟩ := h.1.2.2 i j
    obtain ⟨N, hN, e₂⟩ := h.1.2.2 i u
    exact ⟨algebraic_invariant_below hd ha (hS h) j, algebraic_invariant_below hd ha (hS h) i,
      (hb p h hM hN e₁ e₂).1⟩
  exact (hE.union hfin).subset (fun p hp => (em (p ∈ E)).imp_right (fun h => ⟨hp, h⟩))

end
end ZilberPink.Legendre.ModularValuation
