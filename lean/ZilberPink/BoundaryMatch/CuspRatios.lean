import ZilberPink.BoundaryMatch.CuspGap
import ZilberPink.BoundaryMatch.Disk
import ZilberPink.HeckeRatio.Parameter

/-!
# Two divergent invariants with a leading ratio of infinite order

Choose lifts with bounded real parts and compare the logarithm of the
limiting ratio with an algebraic combination of the limiting quadratic
period. The separation estimate is uniform in both isogeny degrees.
-/

/-!
## Arithmetic complexity of rational expressions

Fix the algebraic constants and the expression. The degrees are
bounded and the logarithmic sizes grow at most linearly in the
bit limit on the integer arguments.
-/

namespace ZilberPink.RatioLog
open Precision Precision.LineApprox
noncomputable section
variable {X : Type*} {k : X → ℕ} {f g : X → ℂ}

def BitBound (f : X → ℂ) (k : X → ℕ) : Prop :=
  ∃ d a : ℕ, ∀ x, Bounded (f x) d (a * (k x + 1))

namespace BitBound

theorem const {c : ℂ} (hc : IsAlgebraic ℚ c) : BitBound (fun _ => c) k := by
  obtain ⟨d, a, h⟩ := exists_bounded hc
  exact ⟨d, a, fun x => h.mono le_rfl (Nat.le_mul_of_pos_right _ (by omega))⟩

theorem int (i : X → ℤ) (h : ∀ x, |i x| ≤ 2 ^ k x) : BitBound (fun x => (i x : ℂ)) k := by
  let K := Precision.Gaussian.field
  refine ⟨Module.finrank ℚ K, 1, fun x => ?_⟩
  have hb := Sized.int (K := K) (h x)
  refine ⟨K, inferInstance, i x, rfl, le_rfl, 1, by omega, one_le_pow₀ (by decide), ?_⟩
  simpa only [Nat.cast_one, one_mul] using hb.mono (Nat.le_succ _)

theorem nat (i : X → ℕ) (h : ∀ x, i x ≤ 2 ^ k x) : BitBound (fun x => (i x : ℂ)) k := by
  have hb := int (k := k) (fun x => i x) (fun x => by
    rw [Int.abs_natCast]; exact_mod_cast h x)
  simpa only [Int.cast_natCast] using hb

private theorem binary {op : ℂ → ℂ → ℂ} (hf : BitBound f k) (hg : BitBound g k)
    (h : ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (x y : K) (m n : ℕ),
      HeightLE x m → HeightLE y n →
      ∃ t : K, (t:ℂ) = op x y ∧ HeightLE t (m+n+1)) :
    BitBound (fun x => op (f x) (g x)) k := by
  obtain ⟨d, a, hf⟩ := hf
  obtain ⟨e, b, hg⟩ := hg
  refine ⟨d*e, 2*((2*a+2*b+1)*(d*e)), fun i => ?_⟩
  obtain ⟨K, hK, x, y, hx, hy, hd, ⟨c⟩⟩ := (hf i).join (hg i)
  letI := hK
  have h₁ := height_scaled (show Scaled x _ from ⟨c.a, c.apos, c.a_le, c.first⟩)
  have h₂ := height_scaled (show Scaled y _ from ⟨c.b, c.bpos, c.b_le, c.second⟩)
  obtain ⟨v, hv, ht⟩ := h K x y _ _ h₁ h₂
  have he : 2*(a*(k i+1)) + 2*(b*(k i+1)) + 1 ≤ (2*a+2*b+1)*(k i+1) := by nlinarith
  have hb := bounded_height (ht.mono he) hd
  rw [hv, hx, hy, mul_right_comm (2*a+2*b+1), ←mul_assoc 2] at hb
  exact hb

theorem add (hf : BitBound f k) (hg : BitBound g k) : BitBound (fun x => f x + g x) k :=
  hf.binary hg (fun _ _ x y _ _ hx hy => ⟨x+y, rfl, hx.add hy⟩)

theorem sub (hf : BitBound f k) (hg : BitBound g k) : BitBound (fun x => f x - g x) k :=
  hf.binary hg (fun _ _ x y _ _ hx hy => ⟨x-y, rfl, height_sub hx hy⟩)

theorem mul (hf : BitBound f k) (hg : BitBound g k) : BitBound (fun x => f x * g x) k :=
  hf.binary hg (fun _ _ x y _ _ hx hy => ⟨x*y, rfl, (hx.mul hy).mono (Nat.le_succ _)⟩)

theorem div (hf : BitBound f k) (hg : BitBound g k) : BitBound (fun x => f x / g x) k :=
  hf.binary hg (fun _ _ x y _ _ hx hy => ⟨x/y, rfl, (height_div hx hy).mono (Nat.le_succ _)⟩)

theorem pow (hf : BitBound f k) (n : ℕ) : BitBound (fun x => f x ^ n) k := by
  induction n with
  | zero => simpa only [pow_zero] using const (k := k) isAlgebraic_one
  | succ n ih => simpa only [pow_succ] using ih.mul hf

theorem diagonal (hf : BitBound f k) :
    ∃ a : ℕ, ∀ x, Bounded (f x) (a*(k x+1)) (a*(k x+1)) := by
  obtain ⟨d, a, h⟩ := hf
  exact ⟨d+a, fun x => (h x).mono
    ((Nat.le_add_right d a).trans (Nat.le_mul_of_pos_right _ (by omega)))
    (Nat.mul_le_mul_right _ (Nat.le_add_left a d))⟩

end BitBound
end
end ZilberPink.RatioLog

/-! The logarithm on the varying part of the ratio is taken near one.
The fixed factor can lie on the branch cut. -/

namespace ZilberPink.Legendre.CM.TwoPoles

open Node hiding ratio
open Filter
open scoped Topology
open private Args lifts log_bound ratio nome_eq nome_sub from ZilberPink.BoundaryMatch.CuspLog
noncomputable section

/-- For any fixed nonzero leading ratio, the two cusp lifts give
an exact logarithmic identity with a bounded integer shift. -/
theorem cusp_log_general {u : ℂ → ℂ} (hu : AnalyticAt ℂ u 0) (h₀ : u 0 = 1)
    (hj : ∀ᶠ s in 𝓝 0, ∀ z : ℂ, 0 < z.im → q z = s * u s → Andre.j z = s⁻¹)
    (m n : ℕ) {R : ℂ} (hr : R ≠ 0) :
    ∃ δ C : ℝ, 0 < δ ∧ 1 ≤ C ∧ ∀ {x y : ℂ} {ε : ℝ}, x ≠ 0 → y ≠ 0 →
      ‖x⁻¹‖ ≤ ε → ‖y⁻¹‖ ≤ ε → ‖y^n / x^m - R‖ ≤ ε → ε ≤ δ →
      ∃ w v : ℂ, Andre.j w = x ∧ Andre.j v = y ∧ 1 ≤ w.im ∧ 1 ≤ v.im ∧
        |w.re| ≤ 1 ∧ |v.re| ≤ 1 ∧ ∃ l : ℤ, |(l : ℝ)| ≤ C ∧
          ‖(m : ℂ) * w - (n : ℂ) * v - l - Complex.log R / κ‖ ≤ C * ε ∧
          κ * ((m : ℂ) * w - (n : ℂ) * v - l) = Complex.log R +
            Complex.log (y^n / (R*x^m) * u x⁻¹ ^ m / u y⁻¹ ^ n) := by
  obtain ⟨a, ha, hb⟩ := Metric.eventually_nhds_iff.mp (lifts hu h₀ hj)
  obtain ⟨K, hK, hk⟩ := log_bound hu h₀ m n
  obtain ⟨b, hb', hd⟩ := Metric.eventually_nhds_iff.mp hk
  let D := max 1 ‖R⁻¹‖
  have hD : 1 ≤ D := le_max_left ..
  let γ := Complex.log R / κ
  let C := 1 + (m : ℝ) + n + ‖γ‖ + K*D
  have hKD : 0 ≤ K*D := by positivity
  refine ⟨min 1 (min a b / 2 / D), C, by positivity,
    by unfold C; linarith [norm_nonneg γ], ?_⟩
  intro x y ε hx hy he₁ he₂ he₃ he
  have hε := (norm_nonneg _).trans he₁
  have heD : ε ≤ D*ε := le_mul_of_one_le_left hε hD
  have he' : D*ε < min a b := by
    rw [mul_comm]
    exact ((le_div_iff₀ (by positivity)).mp (he.trans (min_le_right ..))).trans_lt
      (half_lt_self (lt_min ha hb'))
  have hea := (heD.trans_lt he').trans_le (min_le_left a b)
  simp only [dist_zero_right] at hb hd
  obtain ⟨w, hw, hwj, hwi, hwr⟩ := hb (he₁.trans_lt hea) (inv_ne_zero hx)
  obtain ⟨v, hv, hvj, hvi, hvr⟩ := hb (he₂.trans_lt hea) (inv_ne_zero hy)
  let s : Args := (x⁻¹, y⁻¹, R⁻¹ * (y^n / x^m - R))
  have hs : ‖s‖ ≤ D * ε := by
    refine max_le (he₁.trans heD) (max_le (he₂.trans heD) ?_)
    change ‖R⁻¹ * (y^n / x^m - R)‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul (le_max_right ..) he₃ (by positivity) (by positivity)
  let t := Complex.log (ratio u m n s) / κ
  have ht : ‖t‖ ≤ K*D*ε := by
    rw [mul_assoc]
    exact (hd (hs.trans_lt (he'.trans_le (min_le_right ..)))).trans
      (mul_le_mul_of_nonneg_left hs hK.le)
  have hs' : ratio u m n s = y^n / (R*x^m) * u x⁻¹ ^ m / u y⁻¹ ^ n := by
    simp only [ratio, s, mul_sub, inv_mul_cancel₀ hr, div_eq_mul_inv, mul_inv_rev]
    ring
  have heq : q (m*w - n*v) = R * ratio u m n s := by
    rw [nome_sub, hw, hv, hs']
    simp only [mul_pow, inv_pow, div_eq_mul_inv, mul_inv_rev, inv_inv]
    linear_combination -(y^n * (x^m)⁻¹ * u x⁻¹ ^ m * (u y⁻¹ ^ n)⁻¹) * (mul_inv_cancel₀ hr)
  have hne : ratio u m n s ≠ 0 := right_ne_zero_of_mul (heq ▸ q_ne _)
  have hq : q (m*w - n*v) = q (γ + t) := by
    rw [heq, q_exp, mul_add, Complex.exp_add]
    unfold γ t
    rw [mul_div_cancel₀ _ κ_ne, mul_div_cancel₀ _ κ_ne, Complex.exp_log hr, Complex.exp_log hne]
  obtain ⟨l, hl⟩ := nome_eq.mp hq
  rw [inv_inv] at hwj hvj
  refine ⟨w, v, hwj, hvj, hwi, hvi, hwr, hvr, l, ?_, ?_, ?_⟩
  · have htr : |t.re| ≤ K*D := (Complex.abs_re_le_norm t).trans
      (ht.trans (mul_le_of_le_one_right hKD (he.trans (min_le_left ..))))
    have hγ := Complex.abs_re_le_norm γ
    have hreal := congrArg Complex.re hl
    simp [Complex.mul_re] at hreal
    rw [abs_le] at hwr hvr htr hγ ⊢
    unfold C
    constructor <;> nlinarith only [hreal, hwr.1, hwr.2, hvr.1, hvr.2, htr.1, htr.2, hγ.1, hγ.2]
  · change ‖(m:ℂ)*w - n*v - l - γ‖ ≤ _
    rw [hl, add_sub_cancel_right, add_sub_cancel_left]
    exact ht.trans (mul_le_mul_of_nonneg_right (by unfold C; linarith [norm_nonneg γ]) hε)
  rw [hl, add_sub_cancel_right, mul_add]
  unfold γ t
  rw [mul_div_cancel₀ _ κ_ne, mul_div_cancel₀ _ κ_ne, hs']

end
end ZilberPink.Legendre.CM.TwoPoles

/-! A bounded real part of the cusp period ensures that all four
entries of the isogeny matrix grow at most linearly in the determinant. -/

namespace ZilberPink.Legendre.CM.TwoPoles

open Coordinates.UpperCharts
open private region lattice_gap from ZilberPink.PlaneCurves.Separation
open private lin lin_bound from ZilberPink.BoundaryMatch.CuspGap
noncomputable section

private theorem real_bound (a c : ℤ) {w : ℂ} (hw : |w.re| ≤ 1) :
    |(a:ℝ)| ≤ ‖(a:ℂ)-w*c‖ + |(c:ℝ)| := by
  have h := Complex.abs_re_le_norm ((a:ℂ)-w*c)
  simp only [Complex.sub_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
    mul_zero, sub_zero] at h
  calc
    _ = |((a:ℝ)-w.re*c)+w.re*c| := by rw [sub_add_cancel]
    _ ≤ |(a:ℝ)-w.re*c| + |w.re*c| := abs_add_le ..
    _ ≤ _ := by rw [abs_mul]; exact add_le_add h (mul_le_of_le_one_left (by positivity) hw)

/-- When the target is a cusp lift in the standard strip, the matrix
entries are bounded in terms of the source region and determinant. -/
theorem cusp_matrix_bound {T : ℝ} (hT : 1 ≤ T) :
    ∃ F : ℝ, 0 ≤ F ∧ ∀ {p w : ℂ} {N : ℕ} {A : MatZ}, p ∈ region T →
      1 ≤ w.im → |w.re| ≤ 1 → 0 < N → A.det = N → frac A p = w →
      ∀ i j : Fin 2, |(A i j:ℝ)| ≤ F*N := by
  let R := T^2+T
  refine ⟨(1+T)*(R+T), by unfold R; positivity, ?_⟩
  intro p w N A hp hw hr hN hA he
  obtain ⟨hc, ha⟩ := lin_bound hT hp hw hN hA he (s:=1) (t:=0) (by simp) (by simp)
  obtain ⟨hd, hb⟩ := lin_bound hT hp hw hN hA he (s:=0) (t:=1) (by simp) (by simp)
  simp only [lin, norm_one, norm_zero, mul_one, mul_zero, add_zero, zero_add] at hc ha hd hb
  have hz := norm_le_zero_iff.mp hb
  have hh : (A 0 1:ℂ)-w*A 1 1 = -((A 0 0:ℂ)-w*A 1 0)*p := by
    unfold row at hz
    linear_combination hz
  have hR : 0 ≤ R := by unfold R; positivity
  have hRN : 0 ≤ R*N := by positivity
  have hTN : 0 ≤ T*N := by positivity
  have hd' : |(A 1 1:ℝ)| ≤ R*N+(R*N)*T := by
    rw [←Complex.norm_intCast, show (A 1 1:ℂ) = row A p 1 - (A 1 0:ℂ)*p by unfold row; ring]
    exact (norm_sub_le ..).trans (add_le_add hd (by rw [norm_mul]; exact mul_le_mul hc hp.1.le (norm_nonneg _) hRN))
  have hb' : ‖(A 0 1:ℂ)-w*A 1 1‖ ≤ (T*N)*T := by
    rw [hh, norm_mul, norm_neg]
    exact mul_le_mul ha hp.1.le (norm_nonneg _) hTN
  rw [Complex.norm_intCast] at hc
  change |(A 1 0:ℝ)| ≤ R*N at hc
  have h₁ := (real_bound (A 0 0) (A 1 0) hr).trans (add_le_add ha hc)
  have h₂ := (real_bound (A 0 1) (A 1 1) hr).trans (add_le_add hb' hd')
  have h₃ := mul_nonneg hRN (zero_le_one.trans hT)
  have h₄ := mul_nonneg hTN (zero_le_one.trans hT)
  intro i j
  fin_cases i <;> fin_cases j
  · exact h₁.trans (by linarith only [h₃, h₄])
  · exact h₂.trans (by linarith only [hTN])
  · exact hc.trans (by linarith only [h₃, h₄, hTN])
  · exact hd'.trans (by linarith only [h₄, hTN])

/-- Moving the ordinary period moves a cusp lift by at most a
constant times the determinant times the displacement. -/
theorem cusp_frac_bound {T : ℝ} (hT : 1 ≤ T) {p u w : ℂ} {N : ℕ} {A : MatZ}
    (hp : p ∈ region T) (hu : u ∈ region T) (hd : ‖u-p‖ ≤ 1) (hw : 1 ≤ w.im)
    (hN : 0 < N) (hA : A.det = N) (he : frac A p = w) :
    ‖frac A u - w‖ ≤ T^2*N*‖u-p‖ := by
  have hu' : 0 < u.im := pos_of_mul_pos_left (zero_lt_one.trans hu.2) (by positivity)
  have hrow := row_ne (hA.symm ▸ Int.natCast_pos.mpr hN) hu'
  have hl : T⁻¹ ≤ ‖row A u 1‖ := by
    apply le_trans _ (lattice_gap hu' _ _ hrow)
    rw [←one_div]
    exact le_min ((div_le_one (by positivity)).mpr hT) ((div_le_iff₀ (by positivity)).mpr hu.2.le)
  have hi : ‖row A u 1‖⁻¹ ≤ T :=
    (inv_le_comm₀ (norm_pos_iff.mpr hrow) (by positivity)).mpr hl
  have h := (lin_bound hT hp hw hN hA he hd (t:=1) (by simp)).2
  have hf (i) : lin A p (u-p) 1 i = row A u i := by unfold lin row; ring
  rw [hf, hf] at h
  rw [frac, div_sub' hrow, mul_comm (row A u 1), norm_div, div_eq_mul_inv]
  calc
    _ ≤ (T*N*‖u-p‖)*T := mul_le_mul h hi (by positivity) (by positivity)
    _ = _ := by ring

end
end ZilberPink.Legendre.CM.TwoPoles

/-!
## Approximation by a difference of two CM periods

With the CM period and integer weights fixed, the approximants
have bounded degree. Hence the fixed-degree version of the
logarithmic separation theorem suffices.
-/

namespace ZilberPink.Legendre.CM.TwoPoles

open RatioLog Filter
open private budget from ZilberPink.BoundaryMatch.Ordinary
noncomputable section

private structure Sample where
  k : ℕ
  A : MatZ
  B : MatZ
  l : ℤ
  a_size : ∀ i j, |A i j| ≤ 2^k
  b_size : ∀ i j, |B i j| ≤ 2^k
  l_size : |l| ≤ 2^k

private theorem approximation_bits {u : ℂ} (hu : IsAlgebraic ℚ u) (m n : ℕ) :
    BitBound (fun s : Sample => m*frac s.A u - n*frac s.B u - s.l) Sample.k := by
  have hm (t : ℕ) : BitBound (fun _ : Sample => (t:ℂ)) Sample.k :=
    BitBound.const (by simpa using isAlgebraic_algebraMap (A:=ℂ) (t:ℚ))
  have hf (M : Sample → MatZ) (hh : ∀ s i j, |M s i j| ≤ 2^s.k) :
      BitBound (fun s => frac (M s) u) Sample.k := by
    have hr (i : Fin 2) : BitBound (fun s => row (M s) u i) Sample.k := by
      have h (j : Fin 2) := BitBound.int (fun s => M s i j) (fun s => hh s i j)
      exact ((h 0).mul (BitBound.const hu)).add (h 1)
    exact (hr 0).div (hr 1)
  exact (((hm m).mul (hf Sample.A Sample.a_size)).sub
    ((hm n).mul (hf Sample.B Sample.b_size))).sub (BitBound.int Sample.l Sample.l_size)

theorem powers_injective {R : ℂ} (hr : R ≠ 0) (hi : ∀ k : ℕ, 0 < k → R^k ≠ 1) :
    Function.Injective (fun k : ℕ => R^k) := by
  have aux (i j : ℕ) (h : i < j) (hh : R^i = R^j) : False := by
    apply hi (j-i) (Nat.sub_pos_of_lt h)
    apply mul_right_cancel₀ (pow_ne_zero i hr)
    rw [←pow_add, Nat.sub_add_cancel h.le, one_mul, hh]
  intro i j he
  rcases lt_trichotomy i j with h|h|h
  · exact (aux i j h he).elim
  · exact h
  exact (aux j i h he.symm).elim

/-- Logarithmic separation for weighted transforms of any fixed
algebraic period, uniform in the integer shift and both matrices. -/
theorem approximation_gap {u R : ℂ} (hu : IsAlgebraic ℚ u)
    (ha : IsAlgebraic ℚ R) (hr : R ≠ 0) (hi : ∀ k : ℕ, 0 < k → R^k ≠ 1)
    (m n : ℕ) (F : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 0 < N → ∀ (A B : MatZ) (l : ℤ),
      (∀ i j, |(A i j:ℝ)| ≤ F*(N:ℝ)^2) → (∀ i j, |(B i j:ℝ)| ≤ F*(N:ℝ)^2) →
      |(l:ℝ)| ≤ F*(N:ℝ)^2 →
      1 ≤ Ordinary.cost C N * ‖m*frac A u - n*frac B u - l - Complex.log R / turn‖ := by
  let γ := Complex.log R / turn
  have hR : Complex.exp (turn*γ) = R := by unfold γ; rw [mul_div_cancel₀ _ turn_ne, Complex.exp_log hr]
  obtain ⟨D, a, hb⟩ := approximation_bits hu m n
  obtain ⟨r, hg⟩ := eventually_atTop.mp (RatioLog.separation (w:=turn)
    Complex.exp_two_pi_mul_I turn_norm (hR.symm ▸ ha) (hR.symm ▸ powers_injective hr hi) D)
  obtain ⟨C, hC, h⟩ := budget (r+a+2) F
  refine ⟨C, hC, fun N hN A B l hA hB hl => ?_⟩
  obtain ⟨k, hk, hF, hc⟩ := h N hN
  have hz (z : ℤ) (hh : |(z:ℝ)| ≤ F*(N:ℝ)^2) : |z| ≤ 2^k := by exact_mod_cast hh.trans hF
  let s : Sample := ⟨k, A, B, l, fun i j => hz _ (hA i j), fun i j => hz _ (hB i j), hz _ hl⟩
  let β := (m:ℂ)*frac A u - n*frac B u - l
  have ha' : a*(k+1) ≤ k^2 := by
    nlinarith only [Nat.mul_le_mul_right (k+1) (show a+1 ≤ k by omega)]
  have hr' : r ≤ k^2 := (show r ≤ k by omega).trans (Nat.le_self_pow (by decide) k)
  have hβ : Bounded β D (k^2) := (hb s).mono le_rfl ha'
  have hgap := (hg (k^2) hr' β hβ).le
  rw [←one_div, div_le_iff₀ (b_pos _), mul_comm] at hgap
  have ht : b ((k^2)^12) ≤ Ordinary.cost C N := by
    refine (b_mono ?_).trans hc
    rw [←pow_mul]
    exact Nat.pow_le_pow_right (by omega) (by decide)
  exact hgap.trans (mul_le_mul_of_nonneg_right ht (norm_nonneg _))

end
end ZilberPink.Legendre.CM.TwoPoles

/-!
## Two poles and a CM limit with leading ratio of infinite order

At the fixed CM period, the transforms by the two isogeny matrices
give an algebraic approximation to the normalized logarithm of
the leading ratio. Their error is bounded by the matrix levels
times the period displacement plus the cusp logarithm error.
-/

namespace ZilberPink.Legendre.CM.TwoPoles

open Filter Ordinary Coordinates.UpperCharts
open scoped Topology
open private region region_open region_large power_bound from ZilberPink.PlaneCurves.Separation
noncomputable section

private theorem period_gap {u R : ℂ} (hu : IsAlgebraic ℚ u)
    (ha : IsAlgebraic ℚ R) (hr : R ≠ 0) (hi : ∀ k : ℕ, 0 < k → R^k ≠ 1)
    (m n : ℕ) {T K : ℝ} (hT : 1 ≤ T) (hK : 1 ≤ K) (huT : u ∈ region T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p w v : ℂ} {M N : ℕ} {d : ℝ}, p ∈ region T → ‖u-p‖ ≤ 1 →
      1 ≤ w.im → 1 ≤ v.im → |w.re| ≤ 1 → |v.re| ≤ 1 → 0 < M → 0 < N →
      Correspondence M (Andre.j p) (Andre.j w) → Correspondence N (Andre.j p) (Andre.j v) →
      ∀ l : ℤ, |(l:ℝ)| ≤ K → ‖(m:ℂ)*w - n*v - l - Complex.log R / Node.κ‖ ≤ K*d →
      1 ≤ cost C (max M N) * max d ‖u-p‖ := by
  obtain ⟨F, hF, hsize⟩ := cusp_matrix_bound hT
  obtain ⟨C, hC, hgap⟩ := approximation_gap hu ha hr hi m n (max F K)
  let L := ((m:ℝ)+n)*T^2 + K
  refine ⟨C + (|L|+2), by positivity, ?_⟩
  intro p w v M N d hp hup hw hv hw' hv' hM hN hmw hnv l hl hd
  have hp' : 0 < p.im := pos_of_mul_pos_left (zero_lt_one.trans hp.2) (by positivity)
  obtain ⟨A, hA, hwA⟩ := (correspondence_iff_frac hM hp' (zero_lt_one.trans_le hw)).mp hmw
  obtain ⟨B, hB, hvB⟩ := (correspondence_iff_frac hN hp' (zero_lt_one.trans_le hv)).mp hnv
  let H := max M N
  have hH : 0 < H := hM.trans_le (le_max_left ..)
  have hH' : 1 ≤ (H:ℝ) := Nat.one_le_cast.mpr hH
  have hh : (H:ℝ) ≤ (H:ℝ)^2 := le_self_pow₀ hH' (by decide)
  have hm : (M:ℝ) ≤ (H:ℝ)^2 := (Nat.cast_le.mpr (le_max_left M N)).trans hh
  have hn : (N:ℝ) ≤ (H:ℝ)^2 := (Nat.cast_le.mpr (le_max_right M N)).trans hh
  have hK' : K ≤ K*(H:ℝ)^2 := le_mul_of_one_le_right (by positivity) (hH'.trans hh)
  have hg := hgap H hH A B l
    (fun i j => (hsize hp hw hw' hM hA hwA i j).trans
      (mul_le_mul (le_max_left F K) hm (by positivity) (by positivity)))
    (fun i j => (hsize hp hv hv' hN hB hvB i j).trans
      (mul_le_mul (le_max_left F K) hn (by positivity) (by positivity)))
    (hl.trans (hK'.trans (mul_le_mul_of_nonneg_right (le_max_right F K) (by positivity))))
  let D := max d ‖u-p‖
  have hD : 0 ≤ D := (norm_nonneg _).trans (le_max_right ..)
  have hpD : ‖u-p‖ ≤ D := le_max_right ..
  have ha' : ‖frac A u - w‖ ≤ T^2*(H:ℝ)^2*D :=
    (cusp_frac_bound hT hp huT hup hw hM hA hwA).trans (by gcongr)
  have hb' : ‖frac B u - v‖ ≤ T^2*(H:ℝ)^2*D :=
    (cusp_frac_bound hT hp huT hup hv hN hB hvB).trans (by gcongr)
  let γ := Complex.log R / Node.κ
  have hd' : ‖(m:ℂ)*w - n*v - l - γ‖ ≤ K*(H:ℝ)^2*D :=
    (hd.trans (mul_le_mul_of_nonneg_left (le_max_left ..) (by positivity))).trans
      (mul_le_mul_of_nonneg_right hK' hD)
  have he : ‖(m:ℂ)*frac A u - n*frac B u - l - γ‖ ≤ L*(H:ℝ)^2*D := by
    rw [show (m:ℂ)*frac A u - n*frac B u - l - γ =
      m*(frac A u - w) - n*(frac B u - v) + (m*w - n*v - l - γ) by ring]
    refine (norm_add_le ..).trans ((add_le_add_left (norm_sub_le ..) _).trans ?_)
    simp only [norm_mul, Complex.norm_natCast]
    calc
      _ ≤ (m:ℝ)*(T^2*(H:ℝ)^2*D) + (n:ℝ)*(T^2*(H:ℝ)^2*D) + K*(H:ℝ)^2*D := by gcongr
      _ = _ := by unfold L; ring
  rw [cost_add, mul_assoc]
  exact hg.trans (mul_le_mul_of_nonneg_left (he.trans
    (mul_le_mul_of_nonneg_right (square_le_cost L hH) hD)) (cost_pos _ _).le)

/-- Near two cusps and a CM limiting invariant, an algebraic
leading ratio of infinite multiplicative order gives uniform
separation for every pair of isogeny levels. -/
theorem separation_nonunity {b Λ : ℂ} (hb : b ∈ Andre.singular)
    (ha : IsAlgebraic ℚ Λ) (hnz : Λ ≠ 0) (hi : ∀ k : ℕ, 0 < k → Λ^k ≠ 1)
    (m n : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {x y z : ℂ} {M N : ℕ}, x ≠ 0 → y ≠ 0 → 0 < M → 0 < N →
      Correspondence M z x → Correspondence N z y →
      1 ≤ cost C (max M N) * max (max ‖x⁻¹‖ ‖y⁻¹‖) (max ‖z-b‖ ‖y^n/x^m-Λ‖) := by
  obtain ⟨u, ⟨hu, hq⟩, rfl⟩ := hb
  obtain ⟨T, hT, huT⟩ := ((eventually_ge_atTop (1:ℝ)).and (region_large hu)).exists
  obtain ⟨k, U, hU, hlift⟩ := j_lift hu
  obtain ⟨r, hr, hl⟩ := Metric.eventually_nhds_iff.mp (hlift _ ((region_open T).mem_nhds huT))
  obtain ⟨t, ht, ht₀, ht'⟩ := Node.rational_cusp
  obtain ⟨δ, K, hδ, hK, hcusp⟩ := cusp_log_general ht.analytic ht₀ ht' m n hnz
  obtain ⟨A, hA, hgap⟩ := period_gap (Disk.slope_alg hq) ha hnz hi m n hT hK huT
  let R := min r (min 1 δ)
  have hR : 0 < R := lt_min hr (lt_min zero_lt_one hδ)
  let F := max R⁻¹ (max 1 U)
  let C := (↑(1+k):ℝ)*A + (|F|+2)
  refine ⟨C, by unfold C; linarith [abs_nonneg F, mul_nonneg (Nat.cast_nonneg (1+k)) hA], ?_⟩
  intro x y z M N hx hy hM hN hm' hn'
  let H := max M N
  have hH : 0 < H := hM.trans_le (le_max_left ..)
  let d := max (max ‖x⁻¹‖ ‖y⁻¹‖) (max ‖z-Andre.j u‖ ‖y^n/x^m-Λ‖)
  have hd : 0 ≤ d := by unfold d; positivity
  have he : cost C H = (cost A H)^(1+k) * cost (|F|+2) H := by unfold C; rw [cost_add, cost_mul]
  have hf := const_le_cost F hH
  change 1 ≤ cost C H*d
  by_cases hs : d < R
  swap
  · have hi : R⁻¹ ≤ cost C H := by
      rw [he]
      exact ((le_max_left ..).trans hf).trans
        (le_mul_of_one_le_left (cost_pos _ _).le (one_le_pow₀ (one_le_cost hA H)))
    rw [←inv_mul_cancel₀ hR.ne']
    exact mul_le_mul hi (le_of_not_gt hs) hR.le (cost_pos _ _).le
  have h₁ : d ≤ 1 := (hs.le.trans (min_le_right ..)).trans (min_le_left ..)
  have hz : ‖z-Andre.j u‖ ≤ d := (le_max_left ..).trans (le_max_right ..)
  have hz' : dist z (Andre.j u) < r := by
    rw [dist_eq_norm]; exact (hz.trans_lt hs).trans_le (min_le_left ..)
  obtain ⟨p, hp, _, hzp, hp₁, hp₂⟩ := hl hz'
  rw [norm_sub_rev p u] at hp₁ hp₂
  obtain ⟨w, v, hxw, hyv, hw, hv, hrw, hrv, l, hl', hlt, _⟩ := hcusp (ε:=d) hx hy
    ((le_max_left ..).trans (le_max_left ..)) ((le_max_right ..).trans (le_max_left ..))
    ((le_max_right ..).trans (le_max_right ..)) ((hs.le.trans (min_le_right ..)).trans (min_le_right ..))
  rw [←hzp, ←hxw] at hm'
  rw [←hzp, ←hyv] at hn'
  have hq' := hgap hp hp₁ hw hv hrw hrv hM hN hm' hn' l hl' hlt
  have hpow := power_bound hd (norm_nonneg _) hd hd zero_le_one (cost_pos A H).le
    h₁ hp₁ (show d^1 ≤ 1*d by simp) (hp₂.trans (mul_le_mul_of_nonneg_left hz hU.le)) hq'
  rw [max_self] at hpow
  rw [he]
  exact hpow.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ((le_max_right ..).trans hf) (pow_nonneg (cost_pos _ _).le _)) hd)

end
end ZilberPink.Legendre.CM.TwoPoles

namespace ZilberPink.Legendre.CM.TwoPoles

/-- Logarithm of the quotient of the local cusp parameters. Its branch is
fixed near a leading ratio of one. -/
noncomputable def cuspTerm (u : ℂ → ℂ) (m n : ℕ) (x y : ℂ) : ℂ :=
  Complex.log (y^n / x^m * u x⁻¹ ^ m / u y⁻¹ ^ n)

end ZilberPink.Legendre.CM.TwoPoles
