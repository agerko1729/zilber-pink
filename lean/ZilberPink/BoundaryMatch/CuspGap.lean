import ZilberPink.BoundaryMatch.CuspLog
import ZilberPink.BoundaryMatch.Ordinary

/-!
# Two cusps and an ordinary limiting period

If two matched periods diverge with the prescribed ratio of nomes,
their difference after rescaling is close to an integer. Clearing
both Möbius denominators gives a quadratic in the third period.
Its leading coefficient is bounded even when the cusp periods grow.
-/

namespace ZilberPink.Legendre.CM.TwoPoles

open Filter Ordinary Coordinates.UpperCharts
open scoped Topology
open private region region_open region_large lattice_gap power_bound from ZilberPink.PlaneCurves.Separation
noncomputable section

/-- Homogeneous rows at (s + tp, t). The choice (1, 0) extracts
the leading coefficient from a product of two rows. -/
private def lin (A : MatZ) (p s t : ℂ) (i : Fin 2) := (A i 0:ℂ)*s + row A p i*t

private theorem lin_bound {T : ℝ} (hT : 1 ≤ T) {p w : ℂ} (hp : p ∈ region T) (hw : 1 ≤ w.im)
    {N : ℕ} (hN : 0 < N) {A : MatZ} (hA : A.det = N) (he : frac A p = w)
    {s t : ℂ} (hs : ‖s‖ ≤ 1) (ht : ‖t‖ ≤ 1) :
    ‖lin A p s t 1‖ ≤ (T^2+T)*N ∧ ‖lin A p s t 0 - w*lin A p s t 1‖ ≤ T*N*‖s‖ := by
  have hp' : 0 < p.im := pos_of_mul_pos_left (zero_lt_one.trans hp.2) (by positivity)
  have hdet : 0 < A.det := hA.symm ▸ Int.natCast_pos.mpr hN
  have hrow := row_ne hdet hp'
  have hz : row A p 0 = w*row A p 1 := (div_eq_iff hrow).mp he
  have hi := frac_im A p
  rw [he, hA, Int.cast_natCast, ←Complex.sq_norm, eq_div_iff (pow_ne_zero _ (norm_ne_zero_iff.mpr hrow))] at hi
  have hr : ‖row A p 1‖ ≤ T*N := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    calc
      _ ≤ w.im*‖row A p 1‖^2 := le_mul_of_one_le_left (by positivity) hw
      _ = (N:ℝ)*p.im := hi
      _ ≤ T*N := by rw [mul_comm]; gcongr; exact (Complex.im_le_norm _).trans hp.1.le
      _ ≤ _ := le_self_pow₀ (one_le_mul_of_one_le_of_one_le hT (Nat.one_le_cast.mpr hN)) (by decide)
  have hc : ‖(A 1 0:ℂ)‖ ≤ T^2*N := by
    have hh : ‖(A 1 0:ℂ)‖ * p.im ≤ ‖row A p 1‖ := by
      simpa [row, Complex.mul_im, abs_mul, abs_of_pos hp'] using Complex.abs_im_le_norm (row A p 1)
    calc
      _ ≤ ‖(A 1 0:ℂ)‖*(p.im*T) := le_mul_of_one_le_right (by positivity) hp.2.le
      _ ≤ (T*N)*T := by rw [←mul_assoc]; exact mul_le_mul_of_nonneg_right (hh.trans hr) (by positivity)
      _ = _ := by ring
  constructor
  · refine (norm_add_le ..).trans ?_
    rw [norm_mul, norm_mul, add_mul]
    exact add_le_add ((mul_le_of_le_one_right (by positivity) hs).trans hc)
      ((mul_le_of_le_one_right (by positivity) ht).trans hr)
  have hl : T⁻¹ ≤ ‖row A p 1‖ := by
    apply le_trans _ (lattice_gap hp' _ _ hrow)
    rw [←one_div]
    exact le_min ((div_le_one (by positivity)).mpr hT) ((div_le_iff₀ (by positivity)).mpr hp.2.le)
  have hd : lin A p s t 0 - w*lin A p s t 1 = (N:ℂ)/row A p 1*s := by
    rw [div_mul_eq_mul_div, eq_div_iff hrow, ←Int.cast_natCast, ←hA, Matrix.det_fin_two]
    unfold lin row at *
    push_cast
    linear_combination (s*(A 1 0:ℂ) + t*((A 1 0:ℂ)*p + A 1 1))*hz
  rw [hd, norm_mul, norm_div, Complex.norm_natCast, div_eq_mul_inv, mul_comm (N:ℝ)]
  gcongr
  exact (inv_le_comm₀ (norm_pos_iff.mpr hrow) (by positivity)).mpr hl

private theorem affine_match {w v : ℂ} (hw : 0 < w.im) {m n : ℕ} (hn : 0 < n)
    (l : ℤ) (he : m*w - n*v - l = 0) : Correspondence (m*n) (Andre.j w) (Andre.j v) := by
  let A : MatZ := !![m, -l; 0, n]
  have ha : A.det = m*n := by simp [A, Matrix.det_fin_two]
  have hv : frac A w = v := by
    simp only [frac, row, A, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Int.cast_natCast, Int.cast_neg, Int.cast_zero, zero_mul, zero_add]
    rw [div_eq_iff (Nat.cast_ne_zero.mpr hn.ne')]
    linear_combination he
  exact ⟨w, hw, rfl, A, by simpa using ha, congrArg Andre.j hv⟩

private theorem obstruction (m n : ℕ) (hn : 0 < n) {T K : ℝ} (hT : 1 ≤ T) (hK : 1 ≤ K) :
    ∃ L : ℝ, ∀ {p u w v : ℂ} {M N : ℕ} {d : ℝ}, p ∈ region T → ‖u-p‖ ≤ 1 →
      1 ≤ w.im → 1 ≤ v.im → 0 < M → 0 < N → Correspondence M (Andre.j p) (Andre.j w) →
      Correspondence N (Andre.j p) (Andre.j v) → ¬Correspondence (m*n) (Andre.j w) (Andre.j v) →
      d ≤ 1 → ∀ l : ℤ, ‖(m:ℂ)*w - n*v - l‖ ≤ K*d →
      ∃ a b c : ℤ, |(a:ℝ)| ≤ L*(↑(max M N):ℝ)^2 ∧ (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) ∧
        ‖(a:ℂ)*u^2+b*u+c‖ ≤ L*(↑(max M N):ℝ)^2*max d ‖u-p‖ := by
  let R := T^2+T
  have hR : 0 ≤ R := by unfold R; positivity
  let L := K*R^2+((m:ℝ)+n)*T*R
  refine ⟨L, ?_⟩
  intro p u w v M N d hp hup hw hv hM hN hmw hnv hno h1 l hl
  have hp' : 0 < p.im := pos_of_mul_pos_left (zero_lt_one.trans hp.2) (by positivity)
  obtain ⟨A, hA, ha⟩ := (correspondence_iff_frac hM hp' (zero_lt_one.trans_le hw)).mp hmw
  obtain ⟨B, hB, hb⟩ := (correspondence_iff_frac hN hp' (zero_lt_one.trans_le hv)).mp hnv
  let C := fun i j => (m:ℤ)*A 0 i*B 1 j - A 1 i*((n:ℤ)*B 0 j+l*B 1 j)
  let a := C 0 0
  let b := C 0 1 + C 1 0
  let c := C 1 1
  let P := fun s t : ℂ => (a:ℂ)*(s+p*t)^2 + b*(s+p*t)*t + c*t^2
  let F := lin A p
  let G := lin B p
  have he (s t : ℂ) : P s t = ((m:ℂ)*w-n*v-l)*F s t 1*G s t 1 +
      (m:ℂ)*(F s t 0-w*F s t 1)*G s t 1 - (n:ℂ)*(G s t 0-v*G s t 1)*F s t 1 := by
    unfold P a b c C F G lin row
    push_cast
    ring
  have hu : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 := by
    by_contra! h
    have hA' := row_ne (hA.symm ▸ Int.natCast_pos.mpr hM) hp'
    have hB' := row_ne (hB.symm ▸ Int.natCast_pos.mpr hN) hp'
    have he' := he 0 1
    simp only [P, h.1, h.2.1, h.2.2, Int.cast_zero, zero_mul, F, G, lin, mul_zero, mul_one, zero_add,
      (div_eq_iff hA').mp ha, (div_eq_iff hB').mp hb, sub_self, add_zero, sub_zero] at he'
    exact hno (affine_match (zero_lt_one.trans_le hw) hn l
      ((mul_eq_zero.mp ((mul_eq_zero.mp he'.symm).resolve_right hB')).resolve_right hA'))
  let H : ℝ := ↑(max M N)
  have hH : 0 ≤ H := by unfold H; positivity
  have hm' : (M:ℝ) ≤ H := Nat.cast_le.mpr (le_max_left M N)
  have hn' : (N:ℝ) ≤ H := Nat.cast_le.mpr (le_max_right M N)
  have hsize (s t : ℂ) (hs : ‖s‖ ≤ 1) (ht : ‖t‖ ≤ 1) : ‖P s t‖ ≤ L*H^2*max d ‖s‖ := by
    obtain ⟨hf, hf'⟩ := lin_bound hT hp hw hM hA ha hs ht
    obtain ⟨hg, hg'⟩ := lin_bound hT hp hv hN hB hb hs ht
    let D := max d ‖s‖
    have hs' : ‖s‖ ≤ D := le_max_right ..
    have hd : d ≤ D := le_max_left ..
    have hD : 0 ≤ D := (norm_nonneg _).trans hs'
    rw [he]
    refine (norm_sub_le ..).trans ((add_le_add_left (norm_add_le ..) _).trans ?_)
    simp only [norm_mul, Complex.norm_natCast]
    calc
      _ ≤ K*D*(R*H)*(R*H) + (m:ℝ)*(T*H*D)*(R*H) + (n:ℝ)*(T*H*D)*(R*H) := by
        have hl' := hl.trans (mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ K))
        have h₁ : ‖F s t 1‖ ≤ R*H := hf.trans (mul_le_mul_of_nonneg_left hm' hR)
        have h₂ : ‖G s t 1‖ ≤ R*H := hg.trans (mul_le_mul_of_nonneg_left hn' hR)
        have h₃ : ‖F s t 0-w*F s t 1‖ ≤ T*H*D := hf'.trans (by gcongr)
        have h₄ : ‖G s t 0-v*G s t 1‖ ≤ T*H*D := hg'.trans (by gcongr)
        gcongr
      _ = _ := by unfold D L; ring
  refine ⟨a, b, c, ?_, hu, ?_⟩
  · simpa [P, H, max_eq_right h1, Complex.norm_intCast] using hsize 1 0 (by simp) (by simp)
  simpa [P, H] using hsize (u-p) 1 hup (by simp)

/-- Outside one fixed correspondence, the simultaneous approach to
the two cusps, the ordinary value and the leading ratio admits a
polylogarithmic bound in the two levels. -/
theorem separation {b : ℂ} (hb : IsAlgebraic ℚ b) (ho : b ∉ Andre.singular)
    {m n : ℕ} (_hm : 0 < m) (hn : 0 < n) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {x y z : ℂ} {M N : ℕ}, x ≠ 0 → y ≠ 0 → 0 < M → 0 < N →
      Correspondence M z x → Correspondence N z y → ¬Correspondence (m*n) x y →
      1 ≤ cost C (max M N) * max (max ‖x⁻¹‖ ‖y⁻¹‖) (max ‖z-b‖ ‖y^n/x^m-1‖) := by
  obtain ⟨u, hu, rfl⟩ : ∃ u : ℂ, 0 < u.im ∧ Andre.j u = b := by
    obtain ⟨t, ht, ht', he⟩ := exists_jInvariant b
    have hp := Patch.covers ht ht'
    exact ⟨_, (Patch.pick t).positive_value hp, (Delta.J_patch _ hp).trans he⟩
  have hq : ¬QuadraticSlope u := fun h => ho ⟨u, ⟨hu, h⟩, rfl⟩
  obtain ⟨T, hT, huT⟩ := ((eventually_ge_atTop (1:ℝ)).and (region_large hu)).exists
  obtain ⟨k, U, hU, hlift⟩ := j_lift hu
  obtain ⟨r, hr, hl⟩ := Metric.eventually_nhds_iff.mp (hlift _ ((region_open T).mem_nhds huT))
  obtain ⟨δ, K, hδ, hK, hcusp⟩ := cusp_log m n
  obtain ⟨B, hB⟩ := obstruction m n hn hT hK
  obtain ⟨L, hL, hgap⟩ := quadratic_gap hu hb hq B
  let A := L + (|B|+2)
  have hA : 0 ≤ A := by unfold A; positivity
  let R := min r (min 1 δ)
  have hR : 0 < R := lt_min hr (lt_min zero_lt_one hδ)
  let F := max R⁻¹ (max 1 U)
  let C := (↑(1+k):ℝ)*A + (|F|+2)
  refine ⟨C, by unfold C; linarith [abs_nonneg F, mul_nonneg (Nat.cast_nonneg (1+k)) hA], ?_⟩
  intro x y z M N hx hy hM hN hm' hn' hxy
  let H := max M N
  have hH : 0 < H := hM.trans_le (le_max_left ..)
  let d := max (max ‖x⁻¹‖ ‖y⁻¹‖) (max ‖z-Andre.j u‖ ‖y^n/x^m-1‖)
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
  obtain ⟨w, v, hxw, hyv, hw, hv, _, _, l, _, hlt⟩ := hcusp (ε:=d) hx hy
    ((le_max_left ..).trans (le_max_left ..)) ((le_max_right ..).trans (le_max_left ..))
    ((le_max_right ..).trans (le_max_right ..)) ((hs.le.trans (min_le_right ..)).trans (min_le_right ..))
  rw [←hzp, ←hxw] at hm'
  rw [←hzp, ←hyv] at hn'
  rw [←hxw, ←hyv] at hxy
  obtain ⟨a, b, c, ha, hnz, hg⟩ := hB hp hp₁ hw hv hM hN hm' hn' hxy h₁ l hlt
  have hq' : 1 ≤ cost A H * max d ‖u-p‖ := by
    unfold A
    rw [cost_add, mul_assoc]
    exact (hgap H hH a b c ha hnz).trans (mul_le_mul_of_nonneg_left (hg.trans
      (mul_le_mul_of_nonneg_right (square_le_cost B hH) (by positivity))) (cost_pos _ _).le)
  have hpow := power_bound hd (norm_nonneg _) hd hd zero_le_one (cost_pos A H).le
    h₁ hp₁ (show d^1 ≤ 1*d by simp) (hp₂.trans (mul_le_mul_of_nonneg_left hz hU.le)) hq'
  rw [max_self] at hpow
  rw [he]
  exact hpow.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ((le_max_right ..).trans hf) (pow_nonneg (cost_pos _ _).le _)) hd)

end
end ZilberPink.Legendre.CM.TwoPoles
