import ZilberPink.PlaneCurves.Separation

/-!
# Separation near an ordinary algebraic center
-/

/-!
## Integer quadratics at ordinary periods

Near a fixed upper half-plane period a nonreal quadratic root has
bounded modulus at every complex embedding. Multiplying it by the
leading coefficient gives an algebraic integer. Thus Schneider's
separation estimate needs only a bound on the leading coefficient.
-/

namespace ZilberPink.Legendre.CM.Ordinary

open Coordinates.UpperCharts Filter Set Polynomial IntermediateField RatioLog
noncomputable section

private theorem conjugate_size {x y : ℂ} {b c : ℤ} (hn : x.im ≠ 0)
    (hx : x^2 = b*x+c) (hy : y^2 = b*y+c) : ‖y‖ = ‖x‖ := by
  have h : x + star x = b := by
    have hi := congrArg Complex.im hx
    simp only [pow_two, Complex.mul_im, Complex.add_im, Complex.intCast_im, Complex.intCast_re, zero_mul, add_zero] at hi
    have hr : x.re + x.re = b := by
      apply mul_right_cancel₀ hn
      linear_combination hi
    apply Complex.ext <;> simp [hr]
  have he : (y-x)*(y-star x) = 0 := by
    linear_combination hy - hx - (y-x)*h
  rcases mul_eq_zero.mp he with h|h
  · rw [sub_eq_zero.mp h]
  rw [sub_eq_zero.mp h, norm_star]

private theorem root_height {x : ℂ} {a b c : ℤ} (ha : 0 < a) (hx : x.im ≠ 0)
    (he : (a:ℂ)*x^2 + b*x+c = 0) {m : ℕ}
    (hs : (a:ℝ) * max 1 ‖x‖ ≤ (2:ℝ)^m) : Bounded x 2 m := by
  lift a to ℕ using ha.le
  have ha' : 0 < a := by exact_mod_cast ha
  let v := (a:ℂ)*x
  let d := -(a:ℤ)*c
  have hv : v^2 = (-b:ℤ)*v+d := by
    unfold v d
    push_cast at he ⊢
    linear_combination (a:ℂ)*he
  let p : Polynomial ℤ := X^2 - (C (-b)*X + C d)
  have hp : p.Monic := by unfold p; monicity!
  have he' : aeval v p = 0 := by simp [p, hv]
  have hvi : IsIntegral ℤ v := ⟨p, hp, he'⟩
  let F := ℚ⟮v⟯
  have : FiniteDimensional ℚ F := adjoin.finiteDimensional hvi.tower_top
  have : NumberField F := NumberField.of_module_finite ℚ _
  have hdeg : Module.finrank ℚ F ≤ 2 := by
    let q := p.map (algebraMap ℤ ℚ)
    have heq : aeval v q = 0 := by simp [q, p, hv]
    unfold F
    rw [adjoin.finrank (show IsIntegral ℚ v from hvi.tower_top)]
    refine (natDegree_le_of_dvd (minpoly.dvd ℚ _ heq) (hp.map _).ne_zero).trans ?_
    apply natDegree_map_le.trans
    unfold p
    compute_degree!
  let u : F := ⟨v, mem_adjoin_simple_self ℚ v⟩
  have hu : u^2 = (-b:ℤ)*u+d := Subtype.ext hv
  have h₀ : v.im ≠ 0 := by simp [v, Complex.mul_im, ha'.ne', hx]
  have h₁ : (a:ℝ) ≤ 2^m := (le_mul_of_one_le_right (by positivity) (le_max_left ..)).trans hs
  have h₂ : ‖v‖ ≤ (2:ℝ)^m := by
    rw [show v = (a:ℂ)*x from rfl, norm_mul, Complex.norm_natCast]
    exact (mul_le_mul_of_nonneg_left (le_max_right ..) (by positivity)).trans hs
  refine ⟨F, inferInstance, u/a, ?_, hdeg, a, ha', by exact_mod_cast h₁, ?_⟩
  · change (a:ℂ)*x/a = x
    exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr ha'.ne')
  rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr ha'.ne')]
  refine ⟨(isIntegral_algebraMap_iff (algebraMap F ℂ).injective).mp hvi, fun σ => ?_⟩
  have ht := congrArg σ hu
  simp only [map_pow, map_add, map_mul, map_intCast] at ht
  exact (conjugate_size h₀ hv ht).le.trans h₂

/-- The exponential factor in Schneider's estimate at logarithmic height. -/
def cost (C : ℝ) (N : ℕ) := Real.exp (C*(1+Real.log (N:ℝ))^72)

theorem cost_pos (C : ℝ) (N : ℕ) : 0 < cost C N := Real.exp_pos _

theorem one_le_cost {C : ℝ} (hC : 0 ≤ C) (N : ℕ) : 1 ≤ cost C N := by
  unfold cost
  apply Real.one_le_exp_iff.mpr
  positivity

theorem cost_add (A B : ℝ) (N : ℕ) : cost (A+B) N = cost A N * cost B N := by
  rw [cost, cost, cost, add_mul, Real.exp_add]

theorem cost_mul (k : ℕ) (C : ℝ) (N : ℕ) : cost (k*C) N = (cost C N)^k := by
  rw [cost, cost, mul_assoc, Real.exp_nat_mul]

private theorem square_bound (B : ℝ) {N : ℕ} (hn : 0 < N) :
    B*(N:ℝ)^2 ≤ Real.exp ((|B|+2)*(1+Real.log (N:ℝ))) := by
  have h₁ : B ≤ Real.exp |B| := (le_abs_self _).trans (by linarith only [Real.add_one_le_exp |B|])
  have h₂ := Real.log_nonneg (Nat.one_le_cast.mpr hn : (1:ℝ) ≤ N)
  calc
    _ ≤ Real.exp |B| * (N:ℝ)^2 := mul_le_mul_of_nonneg_right h₁ (sq_nonneg _)
    _ = Real.exp (|B|+2*Real.log (N:ℝ)) := by
      rw [Real.exp_add, two_mul, Real.exp_add, Real.exp_log (by positivity), pow_two]
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith only [mul_nonneg (abs_nonneg B) h₂])

theorem square_le_cost (B : ℝ) {N : ℕ} (hn : 0 < N) : B*(N:ℝ)^2 ≤ cost (|B|+2) N := by
  refine (square_bound B hn).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  have h := Real.log_nonneg (Nat.one_le_cast.mpr hn : (1:ℝ) ≤ N)
  simpa only [pow_one] using (pow_le_pow_right₀ (show (1:ℝ) ≤ 1+Real.log (N:ℝ) by linarith) (by decide : 1 ≤ 72))

private theorem budget (M : ℕ) (B : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 0 < N → ∃ m : ℕ, M ≤ m ∧
      B*(N:ℝ)^2 ≤ (2:ℝ)^m ∧ (2:ℝ)^(m^72) ≤ cost C N := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let A := (|B|+2)/Real.log 2
  let R := (M:ℝ)+A+1
  have hA : 0 < A := by unfold A; positivity
  have hR : 0 < R := by unfold R; positivity
  refine ⟨R^72*Real.log 2, by positivity, fun N hn => ?_⟩
  let t := 1 + Real.log (N:ℝ)
  have ht : 1 ≤ t := le_add_of_nonneg_right (Real.log_nonneg (Nat.one_le_cast.mpr hn))
  let m := M + ⌈A*t⌉₊
  have hm : A*t ≤ (m:ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_add_left ..))
  have hm' : (m:ℝ) ≤ R*t := by
    unfold m R
    rw [Nat.cast_add]
    have hh := Nat.ceil_lt_add_one (show 0 ≤ A*t by positivity)
    have hv := le_mul_of_one_le_right (Nat.cast_nonneg (α:=ℝ) M) ht
    linarith only [hh, hv, ht]
  have he (n : ℕ) : (2:ℝ)^n = Real.exp ((n:ℝ)*Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  refine ⟨m, Nat.le_add_right .., (square_bound B hn).trans ?_, ?_⟩
  · rw [he, Real.exp_le_exp]
    rw [show A*t = (|B|+2)*t/Real.log 2 by unfold A; ring, div_le_iff₀ hl] at hm
    exact hm
  rw [he, cost, Real.exp_le_exp, Nat.cast_pow, mul_right_comm (R^72), ←mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hm' _) hl.le

theorem const_le_cost (B : ℝ) {N : ℕ} (hn : 0 < N) : B ≤ cost (|B|+2) N := by
  by_cases h : 0 ≤ B
  · exact (le_mul_of_one_le_right h (one_le_pow₀ (Nat.one_le_cast.mpr hn))).trans (square_le_cost B hn)
  exact (le_of_not_ge h).trans (cost_pos _ _).le

private theorem root_gap {z : ℂ} (hz : 0 < z.im) (hj : IsAlgebraic ℚ (Andre.j z))
    (hq : ¬QuadraticSlope z) (B : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ), 0 < N →
      (1 ≤ cost C N * z.im) ∧
      ∀ (a b c : ℤ) (x : ℂ), a ≠ 0 → |(a:ℝ)| ≤ B*(N:ℝ)^2 →
        (a:ℂ)*x^2+b*x+c = 0 → 1 ≤ cost C N * ‖z-x‖ := by
  obtain ⟨M, hM⟩ := eventually_atTop.1 (Schneider.separation hz hj hq 2)
  obtain ⟨C, hC, h⟩ := budget M (B*(1+‖z‖))
  let D := |z.im⁻¹|+2
  have hD : 0 < D := by unfold D; positivity
  refine ⟨D+C, add_pos hD hC, fun N hn => ?_⟩
  have hp := cost_pos (D+C) N
  have h₁ : 1 ≤ cost (D+C) N * z.im := by
    rw [←div_le_iff₀ hz, one_div, cost_add]
    exact (const_le_cost z.im⁻¹ hn).trans
      (le_mul_of_one_le_right (cost_pos D N).le (one_le_cost hC.le N))
  refine ⟨h₁, fun a b c x ha ha' he => ?_⟩
  by_cases hi : x.im = 0
  · have hh := Complex.im_le_norm (z-x)
    rw [Complex.sub_im, hi, sub_zero] at hh
    exact h₁.trans (mul_le_mul_of_nonneg_left hh hp.le)
  by_cases hd : 1 ≤ ‖z-x‖
  · exact one_le_mul_of_one_le_of_one_le (one_le_cost (by positivity) N) hd
  obtain ⟨m, hm, hs, hb⟩ := h N hn
  have hsize : |(a:ℝ)| * max 1 ‖x‖ ≤ (2:ℝ)^m := by
    apply le_trans _ hs
    rw [mul_right_comm B]
    have ht : ‖x‖ ≤ 1+‖z‖ := by
      rw [norm_sub_rev] at hd
      linarith only [hd, norm_sub_norm_le x z]
    exact mul_le_mul ha' (max_le (by linarith only [norm_nonneg z]) ht) (by positivity)
      ((abs_nonneg _).trans ha')
  have hx : Bounded x 2 m := by
    rcases lt_or_gt_of_ne ha with ha|ha
    · have he' : (↑(-a):ℂ)*x^2+↑(-b)*x+↑(-c) = 0 := by push_cast; linear_combination -he
      rw [abs_of_neg (show (a:ℝ) < 0 by exact_mod_cast ha), ←Int.cast_neg] at hsize
      exact root_height (neg_pos.mpr ha) hi he' hsize
    rw [abs_of_pos (Int.cast_pos.mpr ha)] at hsize
    exact root_height ha hi he hsize
  have ht := (hM m hm x hx).le
  change ((2:ℝ)^(m^72))⁻¹ ≤ ‖x-z‖ at ht
  rw [norm_sub_rev, ←one_div, div_le_iff₀ (by positivity), mul_comm] at ht
  rw [cost_add]
  exact ht.trans (mul_le_mul_of_nonneg_right
    (hb.trans (le_mul_of_one_le_left (cost_pos C N).le (one_le_cost hD.le N))) (norm_nonneg _))

/-- The two lower coefficients may be arbitrary. -/
theorem quadratic_gap {z : ℂ} (hz : 0 < z.im) (hj : IsAlgebraic ℚ (Andre.j z))
    (hq : ¬QuadraticSlope z) (B : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ), 0 < N → ∀ (a b c : ℤ), |(a:ℝ)| ≤ B*(N:ℝ)^2 →
      (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) → 1 ≤ cost C N * ‖(a:ℂ)*z^2+b*z+c‖ := by
  obtain ⟨C, hC, h⟩ := root_gap hz hj hq B
  refine ⟨C+C, add_pos hC hC, fun N hn a b c ha' hu => ?_⟩
  have h₁ := one_le_cost hC.le N
  have hp := cost_pos C N
  obtain ⟨hi, hr⟩ := h N hn
  have hint (t : ℤ) (ht : t ≠ 0) : (1:ℝ) ≤ ‖(t:ℂ)‖ := by
    rw [Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs ht
  rw [cost_add]
  by_cases ha : a = 0
  · rw [ha, Int.cast_zero, zero_mul, zero_add, mul_assoc]
    refine one_le_mul_of_one_le_of_one_le h₁ ?_
    by_cases hb : b = 0
    · rw [hb, Int.cast_zero, zero_mul, zero_add]
      exact one_le_mul_of_one_le_of_one_le h₁ (hint c (by simpa [ha, hb] using hu))
    have ht := Complex.abs_im_le_norm ((b:ℂ)*z+c)
    simp only [Complex.add_im, Complex.mul_im, Complex.intCast_im, Complex.intCast_re,
      zero_mul, add_zero, abs_mul, abs_of_pos hz, ←Complex.norm_intCast] at ht
    exact hi.trans (mul_le_mul_of_nonneg_left
      ((le_mul_of_one_le_left hz.le (hint b hb)).trans ht) hp.le)
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq ((b:ℂ)^2-4*a*c) (by decide : 0 < 2)
  let x := (-(b:ℂ)+s)/(2*a)
  let y := (-(b:ℂ)-s)/(2*a)
  have ha₀ : (a:ℂ) ≠ 0 := Int.cast_ne_zero.mpr ha
  have he (v : ℂ) : (a:ℂ)*v^2+b*v+c = a*(v-x)*(v-y) := by
    unfold x y
    field_simp
    linear_combination hs
  have hx := hr a b c x ha ha' (by rw [he, sub_self, mul_zero, zero_mul])
  have hy := hr a b c y ha ha' (by rw [he, sub_self, mul_zero])
  rw [he, norm_mul, norm_mul]
  calc
    _ ≤ ‖(a:ℂ)‖*((cost C N*‖z-x‖)*(cost C N*‖z-y‖)) :=
      one_le_mul_of_one_le_of_one_le (hint a ha) (one_le_mul_of_one_le_of_one_le hx hy)
    _ = _ := by ring

end
end ZilberPink.Legendre.CM.Ordinary

/-!
## Separation at an algebraic ordinary center

Cross multiplication with a fixed correspondence, or multiplication
by a conjugate factor at a CM target, gives an integer quadratic
in the ordinary source period. Only the leading coefficient needs
to be controlled. The local lifts of j preserve the form of the
exponential separation estimate.
-/

namespace ZilberPink.Legendre.CM

open private region region_open region_large row_bound gap near_bound power_bound
  from ZilberPink.PlaneCurves.Separation

namespace Ordinary

open Coordinates.UpperCharts Filter Set
open scoped Topology
noncomputable section

private theorem transfer {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im)
    (hj : IsAlgebraic ℚ (Andre.j z)) (hq : ¬QuadraticSlope z) (S : ℂ → ℂ → Prop)
    (h : ∀ T : ℝ, 1 ≤ T → z ∈ region T → w ∈ region T → ∃ B : ℝ,
      ∀ {p q : ℂ}, p ∈ region T → q ∈ region T → ∀ {N : ℕ} {A : MatZ},
        0 < N → A.det = N → frac A p = q → S (Andre.j p) (Andre.j q) →
        ∃ a b c : ℤ, |(a:ℝ)| ≤ B*(N:ℝ)^2 ∧ (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) ∧
          ‖(a:ℂ)*z^2+b*z+c‖ ≤ B*(N:ℝ)^2*max ‖p-z‖ ‖q-w‖) :
    ∃ C : ℝ, 0 < C ∧ ∀ {x y : ℂ} {N : ℕ}, 0 < N → Correspondence N x y →
      S x y → 1 ≤ cost C N * max ‖x-Andre.j z‖ ‖y-Andre.j w‖ := by
  obtain ⟨T, hT, hzT, hwT⟩ := ((eventually_ge_atTop (1:ℝ)).and ((region_large hz).and (region_large hw))).exists
  obtain ⟨B, hB⟩ := h T hT hzT hwT
  obtain ⟨L, hL, hl⟩ := quadratic_gap hz hj hq B
  let K := L + (|B|+2)
  have hK : 0 < K := by unfold K; positivity
  obtain ⟨n, U, hU, hu⟩ := j_lift hz
  obtain ⟨m, V, hV, hv⟩ := j_lift hw
  obtain ⟨r, hr, hp⟩ := Metric.eventually_nhds_iff.mp (hu _ ((region_open T).mem_nhds hzT))
  obtain ⟨s, hs, hq'⟩ := Metric.eventually_nhds_iff.mp (hv _ ((region_open T).mem_nhds hwT))
  let R := min r s
  have hR : 0 < R := lt_min hr hs
  let F := max R⁻¹ (max U V)
  let C := (↑(n+m):ℝ)*K + (|F|+2)
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C, hC, fun {x y N} hN he hS => ?_⟩
  let d := max ‖x-Andre.j z‖ ‖y-Andre.j w‖
  have hd : 0 ≤ d := (norm_nonneg _).trans (le_max_left ..)
  have hc : cost C N = (cost K N)^(n+m) * cost (|F|+2) N := by unfold C; rw [cost_add, cost_mul]
  have hf := const_le_cost F hN
  change 1 ≤ cost C N*d
  by_cases hh : d < R
  swap
  · have hi : R⁻¹ ≤ cost C N := by
      rw [hc]
      exact ((le_max_left ..).trans hf).trans
        (le_mul_of_one_le_left (cost_pos _ _).le (one_le_pow₀ (one_le_cost hK.le N)))
    rw [←inv_mul_cancel₀ hR.ne']
    exact mul_le_mul hi (le_of_not_gt hh) hR.le (cost_pos _ _).le
  have hx : dist x (Andre.j z) < r := by
    rw [dist_eq_norm]
    exact ((le_max_left ..).trans_lt hh).trans_le (min_le_left ..)
  have hy : dist y (Andre.j w) < s := by
    rw [dist_eq_norm]
    exact ((le_max_right ..).trans_lt hh).trans_le (min_le_right ..)
  obtain ⟨p, hp', hp₀, hxp, hp₁, hp₂⟩ := hp hx
  obtain ⟨q, hq'', hq₀, hyq, hq₁, hq₂⟩ := hq' hy
  rw [←hxp, ←hyq] at he hS
  obtain ⟨A, hA, he⟩ := (correspondence_iff_frac hN hp₀ hq₀).mp he
  obtain ⟨a, b, c, ha, hn, hg⟩ := hB hp' hq'' hN hA he hS
  have hg' : 1 ≤ cost K N * max ‖p-z‖ ‖q-w‖ := by
    unfold K
    rw [cost_add, mul_assoc]
    exact (hl N hN a b c ha hn).trans (mul_le_mul_of_nonneg_left (hg.trans
      (mul_le_mul_of_nonneg_right (square_le_cost B hN) (by positivity))) (cost_pos _ _).le)
  have hv' := power_bound (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
    hU.le (cost_pos K N).le hp₁ hq₁ hp₂ hq₂ hg'
  rw [hc]
  exact hv'.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ((le_max_right ..).trans hf) (pow_nonneg (cost_pos _ _).le _)) hd)

/-- Off one fixed correspondence, an algebraic ordinary source and
an isogenous target admit uniform separation for all determinants. -/
theorem separated_related {a b : ℂ} (ha : IsAlgebraic ℚ a) (hn : a ∉ Andre.singular)
    (hr : IncidenceCount.relatedJ a b) :
    ∃ (C : ℝ) (D : ℕ), 0 < C ∧ 0 < D ∧ ∀ {x y : ℂ} {N : ℕ}, 0 < N → Correspondence N x y →
      ¬Correspondence D x y → 1 ≤ cost C N * max ‖x-a‖ ‖y-b‖ := by
  obtain ⟨D, hD, z, hz, rfl, B, hB, rfl⟩ := hr
  let w := frac B z
  have hdet : 0 < B.det := hB.symm ▸ Int.natCast_pos.mpr hD
  have hw := frac_pos hdet hz
  have hq : ¬QuadraticSlope z := fun h => hn ⟨z, ⟨hz, h⟩, rfl⟩
  suffices h : ∃ C : ℝ, 0 < C ∧ ∀ {x y : ℂ} {N : ℕ}, 0 < N → Correspondence N x y →
      ¬Correspondence D x y → 1 ≤ cost C N * max ‖x-Andre.j z‖ ‖y-Andre.j w‖ by
    obtain ⟨C, hC, h⟩ := h
    exact ⟨C, D, hC, hD, h⟩
  apply transfer hz hw ha hq (fun x y => ¬Correspondence D x y)
  intro T hT _ hwT
  let L := T^3+T*T^3+T
  let R := T^3*(‖(B 1 0:ℂ)‖+‖(B 0 0:ℂ)‖)
  let U := L*‖row B z 1‖
  have hL : 0 < L := by unfold L; positivity
  have hR : 0 ≤ R := by unfold R; positivity
  have hU : 0 ≤ U := by unfold U; positivity
  refine ⟨max R U, fun {p q} hp hq {N A} hN hA he hxy => ?_⟩
  let i := A 0 0*B 1 0 - A 1 0*B 0 0
  let j := A 0 0*B 1 1 + A 0 1*B 1 0 - A 1 0*B 0 1 - A 1 1*B 0 0
  let k := A 0 1*B 1 1 - A 1 1*B 0 1
  have hid (v : ℂ) : (i:ℂ)*v^2 + j*v+k =
      row A v 0 * row B v 1 - row A v 1 * row B v 0 := by
    unfold i j k row
    push_cast
    ring
  have hNN : (N:ℝ) ≤ (N:ℝ)^2 := by
    rw [pow_two]; exact le_mul_of_one_le_left (by positivity) (Nat.one_le_cast.mpr hN)
  have hc := (row_bound hT hp hq hN hA he).2
  refine ⟨i, j, k, ?_, ?_, ?_⟩
  · rw [←Complex.norm_intCast]
    calc
      ‖(i:ℂ)‖ ≤ ‖(A 0 0:ℂ)‖*‖(B 1 0:ℂ)‖+‖(A 1 0:ℂ)‖*‖(B 0 0:ℂ)‖ := by
        unfold i
        push_cast
        rw [←norm_mul, ←norm_mul]
        exact norm_sub_le ..
      _ ≤ (T^3*N)*‖(B 1 0:ℂ)‖ + (T^3*N)*‖(B 0 0:ℂ)‖ := by gcongr <;> apply hc
      _ = R*N := by unfold R; ring
      _ ≤ _ := mul_le_mul (le_max_left ..) hNN (by positivity) (hR.trans (le_max_left ..))
  · by_contra! h
    have hh := hid p
    rw [h.1, h.2.1, h.2.2, Int.cast_zero, zero_mul, zero_mul, zero_add, zero_add] at hh
    have hp' : 0 < p.im := pos_of_mul_pos_left (zero_lt_one.trans hp.2) (by positivity)
    have hdet' : 0 < A.det := hA.symm ▸ Int.natCast_pos.mpr hN
    have hg : frac B p = q := by
      rw [←he, frac, frac, div_eq_div_iff (row_ne hdet hp') (row_ne hdet' hp')]
      linear_combination hh
    exact hxy ⟨p, hp', rfl, B, hB, congrArg Andre.j hg⟩
  have hl := near_bound hT hp hq hN hA he z w hwT.1.le
  have he' : row B z 0 = w * row B z 1 := (div_eq_iff (row_ne hdet hz)).mp rfl
  rw [hid, he', show row A z 0*row B z 1 - row A z 1*(w*row B z 1) =
    gap A z w * row B z 1 by unfold gap; ring, norm_mul]
  calc
    _ ≤ L*N*max ‖p-z‖ ‖q-w‖*‖row B z 1‖ := mul_le_mul_of_nonneg_right hl (norm_nonneg _)
    _ = U*N*max ‖p-z‖ ‖q-w‖ := by unfold U; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul (le_max_right ..) hNN (by positivity) (hU.trans (le_max_right ..))) (by positivity)

private theorem first_column_ne {A : MatZ} (hA : 0 < A.det) {w : ℂ} (hw : w.im ≠ 0) :
    (A 0 0:ℂ)-w*A 1 0 ≠ 0 := by
  intro h
  have hi := congrArg Complex.im h
  have hh : w.im*(A 1 0:ℝ) = 0 := by simpa [Complex.mul_im] using hi
  have hc : A 1 0 = 0 := by exact_mod_cast (mul_eq_zero.mp hh).resolve_left hw
  have ha : A 0 0 = 0 := by simpa [hc] using h
  simp [Matrix.det_fin_two, hc, ha] at hA

/-- An algebraic ordinary source and a CM target admit uniform
separation on every Hecke correspondence. -/
theorem separated_mixed {a b : ℂ} (ha : IsAlgebraic ℚ a) (hn : a ∉ Andre.singular)
    (hb : b ∈ Andre.singular) :
    ∃ C : ℝ, 0 < C ∧ ∀ {x y : ℂ} {N : ℕ}, 0 < N → Correspondence N x y →
      1 ≤ cost C N * max ‖x-a‖ ‖y-b‖ := by
  obtain ⟨z, hz, rfl⟩ : ∃ z : ℂ, 0 < z.im ∧ Andre.j z = a := by
    obtain ⟨t, ht, ht', he⟩ := exists_jInvariant a
    have hp := Patch.covers ht ht'
    exact ⟨_, (Patch.pick t).positive_value hp, (Delta.J_patch _ hp).trans he⟩
  obtain ⟨w, ⟨hw, hw'⟩, rfl⟩ := hb
  have hq : ¬QuadraticSlope z := fun h => hn ⟨z, ⟨hz, h⟩, rfl⟩
  suffices h : ∃ C : ℝ, 0 < C ∧ ∀ {x y : ℂ} {N : ℕ}, 0 < N → Correspondence N x y →
      True → 1 ≤ cost C N * max ‖x-Andre.j z‖ ‖y-Andre.j w‖ by
    obtain ⟨C, hC, h⟩ := h
    exact ⟨C, hC, fun hN he => h hN he trivial⟩
  apply transfer hz hw ha hq (fun _ _ => True)
  obtain ⟨D, i, j, hD, he, _⟩ := integral_quadratic hw hw'
  have hs : (D:ℂ)*(w+star w) = i := by
    have hh := congrArg Complex.im he
    simp only [pow_two, Complex.mul_im, Complex.add_im, Complex.intCast_im, Complex.intCast_re, zero_mul, add_zero] at hh
    have hr : (D:ℝ)*(w.re+w.re) = i := by
      apply mul_right_cancel₀ hw.ne'
      linear_combination hh
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, hr]
  have hv : (D:ℂ)*w*star w = -j := by linear_combination w*hs - he
  have form (r t : ℂ) : (D:ℂ)*r^2-i*r*t-j*t^2 = D*(r-w*t)*(r-star w*t) := by
    linear_combination r*t*hs - t^2*hv
  intro T hT hzT hwT
  let L := T^3+T*T^3+T
  let R := ‖(D:ℂ)‖*L^2
  let U := R*(2*T)
  have hL : 0 < L := by unfold L; positivity
  have hwT' : ‖star w‖ ≤ T := by rw [norm_star]; exact hwT.1.le
  refine ⟨max R U, fun {p q} hp hq {N A} hN hA he _ => ?_⟩
  have hdet : 0 < A.det := hA.symm ▸ Int.natCast_pos.mpr hN
  have hc := (row_bound hT hp hq hN hA he).2
  let a := A 0 0
  let b := A 0 1
  let c := A 1 0
  let d := A 1 1
  let r := D*a^2-i*a*c-j*c^2
  let s := 2*D*a*b-i*(a*d+b*c)-2*j*c*d
  let t := D*b^2-i*b*d-j*d^2
  have hr : (r:ℂ) = D*((a:ℂ)-w*c)*((a:ℂ)-star w*c) := by
    unfold r
    push_cast
    exact form _ _
  have hid : (r:ℂ)*z^2+s*z+t = D*gap A z w*gap A z (star w) := by
    unfold gap
    rw [←form]
    unfold row r s t a b c d
    push_cast
    ring
  have hf (u : ℂ) (hu : ‖u‖ ≤ T) : ‖(a:ℂ)-u*c‖ ≤ L*N := calc
    _ ≤ ‖(a:ℂ)‖+‖u*c‖ := norm_sub_le ..
    _ ≤ T^3*N+T*(T^3*N) := by
      rw [norm_mul]
      exact add_le_add (hc 0) (mul_le_mul hu (hc 1) (by positivity) (by positivity))
    _ ≤ _ := by unfold L; linarith only [show 0 ≤ T*(N:ℝ) by positivity]
  refine ⟨r, s, t, ?_, .inl ?_, ?_⟩
  · rw [←Complex.norm_intCast, hr, norm_mul, norm_mul]
    calc
      _ ≤ ‖(D:ℂ)‖*(L*N)*(L*N) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hf w hwT.1.le) (by positivity))
          (hf (star w) hwT') (by positivity) (by positivity)
      _ = R*(N:ℝ)^2 := by unfold R; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity)
  · suffices h : (r:ℂ) ≠ 0 from Int.cast_ne_zero.mp h
    rw [hr]
    exact mul_ne_zero (mul_ne_zero (Int.cast_ne_zero.mpr hD.ne') (first_column_ne hdet hw.ne'))
      (first_column_ne hdet (neg_ne_zero.mpr hw.ne'))
  have h₁ := near_bound hT hp hq hN hA he z w hwT.1.le
  have h₂ := near_bound hT hp hq hN hA he z (star w) hwT'
  have hd : max ‖p-z‖ ‖q-star w‖ ≤ 2*T := by
    rw [two_mul]
    exact max_le ((norm_sub_le _ _).trans (add_le_add hp.1.le hzT.1.le))
      ((norm_sub_le _ _).trans (add_le_add hq.1.le hwT'))
  have h₃ : ‖gap A z (star w)‖ ≤ L*N*(2*T) :=
    h₂.trans (mul_le_mul_of_nonneg_left hd (by positivity))
  rw [hid, norm_mul, norm_mul]
  calc
    _ ≤ ‖(D:ℂ)‖*(L*N*max ‖p-z‖ ‖q-w‖)*(L*N*(2*T)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left h₁ (by positivity)) h₃ (by positivity) (by positivity)
    _ = U*(N:ℝ)^2*max ‖p-z‖ ‖q-w‖ := by unfold U R; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)) (by positivity)

end
end Ordinary
end ZilberPink.Legendre.CM
