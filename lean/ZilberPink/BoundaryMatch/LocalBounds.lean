import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Analysis.Normed.Field.Ultra
import Mathlib.Tactic.Ring
import ZilberPink.BoundaryMatch.Hecke

/-!
# Locally uniform multiplicative relations

Torsion in a characteristic-zero ultrametric field is uniformly
separated. Where both norms are locally constant and one is strictly
between zero and one, they fix the ratio of any exponents in a power
relation. The remaining ambiguity is a root of unity.
-/

namespace ZilberPink.Legendre.CM.Tate

open Filter IsUltrametricDist
open scoped Topology
noncomputable section
variable {K : Type*} [NormedField K] [IsUltrametricDist K]

private theorem norm_power_sub {u : K} (hu : ‖u‖ = 1) (n : ℕ) : ‖u^n - 1‖ ≤ ‖u - 1‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show u^(n+1) - 1 = (u^n - 1) * u + (u - 1) by rw [pow_succ]; ring]
    apply (norm_add_le_max _ _).trans
    rw [norm_mul, hu, mul_one]
    exact max_le ih le_rfl

private theorem norm_exponent {u : K} (hu : ‖u‖ = 1) (he : u ≠ 1) {n : ℕ} (hn : u^n = 1) :
    ‖(n : K)‖ ≤ ‖u - 1‖ := by
  have hb (j : ℕ) : ‖u^j - 1 - (j : K) * (u - 1)‖ ≤ ‖u - 1‖ * ‖u - 1‖ := by
    induction j with
    | zero => simp [mul_self_nonneg]
    | succ j ih =>
      rw [show u^(j+1) - 1 - ((j+1 : ℕ) : K) * (u - 1) =
        (u^j - 1 - (j : K) * (u - 1)) + (u^j - 1) * (u - 1) by rw [pow_succ, Nat.cast_add, Nat.cast_one]; ring]
      apply (norm_add_le_max _ _).trans
      rw [norm_mul]
      exact max_le ih (mul_le_mul_of_nonneg_right (norm_power_sub hu _) (norm_nonneg _))
  have h := hb n
  rw [hn, sub_self, zero_sub, norm_neg, norm_mul] at h
  exact le_of_mul_le_mul_right h (norm_pos_iff.mpr (sub_ne_zero.mpr he))

omit [IsUltrametricDist K] in
private theorem root_norm {u : K} {n : ℕ} (hn : 0 < n) (hu : u^n = 1) : ‖u‖ = 1 :=
  (pow_eq_one_iff_of_nonneg (norm_nonneg u) hn.ne').mp (by rw [←norm_pow, hu, norm_one])

/-- If there is a positive integer of norm less than one, the
least such integer divides every one of them. -/
private theorem small_integer {p n : ℕ} (hp : 0 < p) (hv : ‖(p : K)‖ < 1)
    (hmin : ∀ j : ℕ, 0 < j → ‖(j : K)‖ < 1 → p ≤ j) (hn : ‖(n : K)‖ < 1) : p ∣ n := by
  have ht : ((n % p : ℕ) : K) = (n : K) - (p : K) * ((n / p : ℕ) : K) := by
    rw [eq_sub_iff_add_eq, ←Nat.cast_mul, ←Nat.cast_add, Nat.mod_add_div]
  have hr : ‖((n % p : ℕ) : K)‖ < 1 := by
    rw [ht, sub_eq_add_neg]
    refine (norm_add_le_max _ _).trans_lt (max_lt hn ?_)
    rw [norm_neg, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (norm_natCast_le_one K _)).trans_lt hv
  by_contra hd
  exact (Nat.mod_lt n hp).not_ge (hmin _ (Nat.pos_of_ne_zero (mt Nat.dvd_of_mod_eq_zero hd)) hr)

variable [CharZero K]

private theorem isolated_one :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (u : K) (n : ℕ), 0 < n → u^n = 1 → ‖u-1‖ < δ → u = 1 := by
  classical
  by_cases h : ∃ p : ℕ, 0 < p ∧ ‖(p : K)‖ < 1
  swap
  · refine ⟨1, zero_lt_one, fun u n hn hu hd => ?_⟩
    by_contra he
    exact h ⟨n, hn, (norm_exponent (root_norm hn hu) he hu).trans_lt hd⟩
  let p := Nat.find h
  obtain ⟨hp, hv⟩ : 0 < p ∧ ‖(p : K)‖ < 1 := Nat.find_spec h
  have hp' : 1 < p := by
    by_contra he
    have he' : p = 1 := by omega
    simp [he'] at hv
  refine ⟨‖(p : K)‖, norm_pos_iff.mpr (Nat.cast_ne_zero.mpr hp.ne'), fun u n => ?_⟩
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn hu hd
    by_contra he
    have h₁ := root_norm hn hu
    have hs := (norm_exponent h₁ he hu).trans_lt (hd.trans hv)
    have hm : p ∣ n := small_integer hp hv (fun j hj hz => Nat.find_min' h ⟨hj, hz⟩) hs
    have ht : (u^(n/p))^p = 1 := by rw [←pow_mul, Nat.div_mul_cancel hm, hu]
    have hne : u^(n/p) ≠ 1 := fun ha => he (ih _ (Nat.div_lt_self hn hp')
      (Nat.div_pos (Nat.le_of_dvd hn hm) hp) ha hd)
    exact ((norm_exponent (root_norm hp ht) hne ht).trans (norm_power_sub h₁ _)).not_gt hd

/-- One positive separation constant works for roots of any orders. -/
theorem separated_roots :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {u v : K} {m n : ℕ}, 0 < m → 0 < n → u^m = 1 → v^n = 1 → dist u v < δ → u = v := by
  obtain ⟨δ, hδ, h⟩ := isolated_one (K := K)
  refine ⟨δ, hδ, fun {u v m n} hm hn hu hv hd => ?_⟩
  have hv' := root_norm hn hv
  have hz : v ≠ 0 := norm_ne_zero_iff.mp (hv'.trans_ne one_ne_zero)
  apply (div_eq_one_iff_eq hz).mp
  apply h _ (m*n) (Nat.mul_pos hm hn)
  · rw [div_pow, pow_mul, hu, mul_comm m n, pow_mul, hv, one_pow, one_pow, div_one]
  rw [←div_self hz, ←sub_div, norm_div, hv', div_one, ←dist_eq_norm]
  exact hd

omit [CharZero K] in
private theorem eventually_norm {x : K} (hx : x ≠ 0) : ∀ᶠ y in 𝓝 x, ‖y‖ = ‖x‖ := by
  filter_upwards [Metric.ball_mem_nhds x (norm_pos_iff.mpr hx)] with y hy
  have h : ‖y-x‖ < ‖x‖ := by simpa only [Metric.mem_ball, dist_eq_norm] using hy
  rw [←sub_add_cancel y x, norm_add_eq_max_of_norm_ne_norm h.ne, max_eq_right h.le]

/-- Near a unit, the ambiguity in a given ratio of positive powers
is uniformly torsion for multiplicatively dependent pairs. -/
theorem power_near_unit {b : K} (hb : ‖b‖ = 1) :
    ∃ d : ℕ, 0 < d ∧ ∀ᶠ w in 𝓝 b, ∀ {u v : K} {s t m n : ℕ}, u ≠ 0 → ‖u‖ < 1 → v ≠ 0 →
      u^s / v^t = w → 0 < n → u^m = v^n → u^(s*d) = v^(t*d) := by
  obtain ⟨δ, hδ, hsep⟩ := separated_roots (K := K)
  have hnear : ∀ᶠ w in 𝓝 b, ‖w‖ = 1 ∧ dist w b < δ :=
    ((eventually_norm (norm_ne_zero_iff.mp (hb.trans_ne one_ne_zero))).mono
      fun _ he => he.trans hb).and (Metric.ball_mem_nhds b hδ)
  have htor : ∃ d : ℕ, 0 < d ∧ ∀ {w : K} {n : ℕ}, dist w b < δ → 0 < n → w^n = 1 → w^d = 1 := by
    by_cases h : ∃ (w : K) (n : ℕ), dist w b < δ ∧ 0 < n ∧ w^n = 1
    · obtain ⟨z, d, hd, hp, he⟩ := h
      refine ⟨d, hp, fun {w n} hw hn he' => ?_⟩
      have hh := hsep hn hp he' he
        ((_root_.dist_triangle_max _ b _).trans_lt (max_lt hw ((dist_comm _ _).trans_lt hd)))
      exact hh.symm ▸ he
    exact ⟨1, Nat.zero_lt_one, fun {w n} hw hn he => (h ⟨w, n, hw, hn, he⟩).elim⟩
  obtain ⟨d, hd, h⟩ := htor
  refine ⟨d, hd, ?_⟩
  filter_upwards [hnear] with w hw
  intro u v s t m n hu hu' hv he hn hmn
  have hst : ‖u‖^s = ‖v‖^t := by
    apply (div_eq_one_iff_eq (pow_ne_zero _ (norm_ne_zero_iff.mpr hv))).mp
    rw [←norm_pow, ←norm_pow, ←norm_div, he, hw.1]
  have hh : s*n = m*t := by
    apply (pow_right_strictAnti₀ (norm_pos_iff.mpr hu) hu').injective
    change ‖u‖^(s*n) = ‖u‖^(m*t)
    have hm : ‖u‖^m = ‖v‖^n := by rw [←norm_pow, ←norm_pow, hmn]
    rw [pow_mul, pow_mul, hst, hm, ←pow_mul, ←pow_mul, mul_comm]
  have hw' : w^n = 1 := by
    rw [←he, div_pow, ←pow_mul, hh, pow_mul, hmn, ←pow_mul, ←pow_mul, mul_comm n t, div_self (pow_ne_zero _ hv)]
  apply (div_eq_one_iff_eq (pow_ne_zero _ hv)).mp
  rw [pow_mul, pow_mul, ←div_pow, he, h hw.2 hn hw']

/-- On a neighborhood of the pair, a single power relation includes
all pairs satisfying any relation with positive integral exponents. -/
theorem local_equation {x y : K} (hx : x ≠ 0) (hx' : ‖x‖ < 1) (hy : y ≠ 0) :
    ∃ s t : ℕ, 0 < s ∧ 0 < t ∧ ∀ᶠ z : K × K in 𝓝 (x, y),
      (∃ m n : ℕ, 0 < m ∧ 0 < n ∧ z.1^m = z.2^n) → z.1^s = z.2^t := by
  let P := fun z : K × K => ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ z.1^m = z.2^n
  by_cases hf : ∃ᶠ z in 𝓝 (x, y), P z
  swap
  · exact ⟨1, 1, Nat.zero_lt_one, Nat.zero_lt_one, (not_frequently.mp hf).mono fun _ hv hp => (hv hp).elim⟩
  have hnorm : ∀ᶠ z : K × K in 𝓝 (x, y), ‖z.1‖ = ‖x‖ ∧ ‖z.2‖ = ‖y‖ :=
    ((continuous_fst.tendsto (x, y)).eventually (eventually_norm hx)).and
      ((continuous_snd.tendsto (x, y)).eventually (eventually_norm hy))
  obtain ⟨u, ⟨s, t, hs, ht, hst⟩, hu, hv⟩ := (hf.and_eventually hnorm).exists
  let q := fun z : K × K => z.1^s / z.2^t
  have hq : ContinuousAt q (x, y) :=
    (continuous_fst.continuousAt.pow s).div (continuous_snd.continuousAt.pow t) (pow_ne_zero _ hy)
  have he : ‖q (x, y)‖ = 1 := by
    have hh : ‖x‖^s = ‖y‖^t := by rw [←hu, ←hv, ←norm_pow, ←norm_pow, hst]
    change ‖x^s / y^t‖ = 1
    rw [norm_div, norm_pow, norm_pow, hh, div_self (pow_ne_zero _ (norm_ne_zero_iff.mpr hy))]
  obtain ⟨d, hd, he⟩ := power_near_unit he
  refine ⟨s*d, t*d, Nat.mul_pos hs hd, Nat.mul_pos ht hd, ?_⟩
  filter_upwards [hq.tendsto.eventually he, hnorm] with z hh hz
  rintro ⟨m, n, _, hn, hmn⟩
  exact hh (norm_pos_iff.mp (hz.1.symm ▸ norm_pos_iff.mpr hx)) (hz.1.trans_lt hx')
    (norm_pos_iff.mp (hz.2.symm ▸ norm_pos_iff.mpr hy)) rfl hn hmn

end
end ZilberPink.Legendre.CM.Tate

/-!
## A common Hecke determinant near two nonintegral values

Pull a neighborhood with a uniform power relation back through
the inverse modular parameter. The product of the two exponents
is a common determinant, including for points with smaller minimal
determinant. At a simultaneous pole the estimate for the
leading term controls the ratio in the two parameters.
-/

namespace ZilberPink.Legendre.CM.Tate
open Node.HeckeTarget Filter
open scoped Topology
noncomputable section
variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
    (τ : Coeff →+* K)

private abbrev nome := Series.q (fun i => τ (coeff i))

private theorem nome_spec {v : K} (hv : 1 < ‖v‖) :
    nome τ v ≠ 0 ∧ ‖nome τ v‖ < 1 ∧ j τ (nome τ v) = v :=
  Series.q_spec (coeff_bound τ) (by rw [coeff_zero, map_one]) hv

private theorem nome_error {v : K} (hv : 1 < ‖v‖) : ‖v * nome τ v - 1‖ ≤ ‖v⁻¹‖ := by
  obtain ⟨hu, hU, he⟩ := nome_spec τ hv
  let f := fun i => τ (coeff i)
  let u := nome τ v
  have h₀ : f 0 = 1 := by unfold f; rw [coeff_zero, map_one]
  have hm : v*u = Series.sum f u := (eq_div_iff hu).mp he.symm
  have hn : ‖v‖ = ‖u‖⁻¹ := (congrArg norm he).symm.trans (Series.norm_j (coeff_bound τ) h₀ hU)
  change ‖v*u - 1‖ ≤ _
  rw [norm_inv, hn, inv_inv, hm, Series.step (f := f) (coeff_bound τ) (u := u) hU, h₀, add_sub_cancel_left, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (Series.norm_sum_le (fun i => coeff_bound τ (i+1)) hU)

variable [IsAlgClosed K]

private theorem nome_power (x y : Coeff) (hx : 1 < ‖τ x‖) (hy : 1 < ‖τ y‖) (N : ℕ) (hN : 0 < N) :
    Correspondence N (x : ℂ) y ↔ ∃ a d : ℕ, a*d = N ∧ (nome τ (τ x))^a = (nome τ (τ y))^d := by
  obtain ⟨hu, hU, he⟩ := nome_spec τ hx
  obtain ⟨hv, hV, hf⟩ := nome_spec τ hy
  exact correspondence τ hN hu hU hv hV he hf

variable [CharZero K]

/-- In a neighborhood of a nonintegral pair, one fixed determinant
suffices for every pair related by any Hecke correspondence. -/
theorem local_correspondence {b c : Coeff}
    (hb : 1 < ‖τ b‖) (hc : 1 < ‖τ c‖) :
    ∃ (ε : ℝ) (D : ℕ), 0 < ε ∧ 0 < D ∧ ∀ x y : Coeff, ‖τ (x-b)‖ < ε → ‖τ (y-c)‖ < ε →
      ∀ N : ℕ, 0 < N → Correspondence N (x : ℂ) y → Correspondence D (x : ℂ) y := by
  let q := nome τ
  have hq {v : K} (hv : 1 < ‖v‖) : ContinuousAt q v :=
    Series.q_continuousAt (coeff_bound τ) (by rw [coeff_zero, map_one]) hv
  obtain ⟨hb₀, hb₁, _⟩ := nome_spec τ hb
  obtain ⟨hc₀, _, _⟩ := nome_spec τ hc
  obtain ⟨s, t, hs, ht, he⟩ := local_equation hb₀ hb₁ hc₀
  let v := (τ b, τ c)
  have hf : ContinuousAt (fun z : K × K => (q z.1, q z.2)) v :=
    ((hq hb).comp_of_eq continuousAt_fst rfl).prodMk ((hq hc).comp_of_eq continuousAt_snd rfl)
  have hh : ∀ᶠ z : K × K in 𝓝 v, 1 < ‖z.1‖ ∧ 1 < ‖z.2‖ :=
    (continuousAt_const.eventually_lt continuousAt_fst.norm hb).and
      (continuousAt_const.eventually_lt continuousAt_snd.norm hc)
  obtain ⟨ε, hε, hu⟩ := Metric.eventually_nhds_iff.mp (hh.and (hf.tendsto.eventually he))
  refine ⟨ε, s*t, hε, Nat.mul_pos hs ht, fun x y hx hy N hN hxy => ?_⟩
  have hv : dist (τ x, τ y) v < ε := by
    change max (dist (τ x) (τ b)) (dist (τ y) (τ c)) < ε
    rw [dist_eq_norm, dist_eq_norm, ←map_sub, ←map_sub]
    exact max_lt hx hy
  obtain ⟨⟨h₁, h₂⟩, hd⟩ := hu hv
  obtain ⟨a, d, had, hq'⟩ := (nome_power τ x y h₁ h₂ N hN).mp hxy
  refine (nome_power τ x y h₁ h₂ _ (Nat.mul_pos hs ht)).mpr ⟨s, t, rfl, ?_⟩
  rw [←had] at hN
  exact hd ⟨a, d, Nat.pos_of_mul_pos_right hN, Nat.pos_of_mul_pos_left hN, hq'⟩

/-- At two poles the same conclusion holds along a prescribed local unit ratio. -/
theorem pole_correspondence (b : Coeff) (hb : ‖τ b‖ = 1) (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    ∃ (ε : ℝ) (D : ℕ), 0 < ε ∧ 0 < D ∧ ∀ x y : Coeff, x ≠ 0 → y ≠ 0 →
      ‖τ x⁻¹‖ < ε → ‖τ y⁻¹‖ < ε → ‖τ (y^n/x^m - b)‖ < ε →
      ∀ N : ℕ, 0 < N → Correspondence N (x : ℂ) y → Correspondence D (x : ℂ) y := by
  obtain ⟨d, hd, ht⟩ := power_near_unit hb
  let f := fun z : K × K × K => z.1 * z.2.1^m / z.2.2^n
  have hf : ContinuousAt f (τ b, 1, 1) := by unfold f; fun_prop (disch := simp)
  have hlim : Tendsto f (𝓝 (τ b, 1, 1)) (𝓝 (τ b)) := by
    simpa only [f, one_pow, mul_one, div_one] using hf.tendsto
  obtain ⟨ε, hε, hE⟩ := Metric.eventually_nhds_iff.mp (hlim.eventually ht)
  have hD := Nat.mul_pos (Nat.mul_pos hm hd) (Nat.mul_pos hn hd)
  refine ⟨min ε 1, _, lt_min hε zero_lt_one, hD, fun x y hx hy hxi hyi hxy N hN hcor => ?_⟩
  rw [map_inv₀] at hxi hyi
  rw [map_sub, map_div₀, map_pow, map_pow] at hxy
  have hx' := (map_ne_zero τ).mpr hx
  have hy' := (map_ne_zero τ).mpr hy
  have hX : 1 < ‖τ x‖ := (inv_lt_one₀ (norm_pos_iff.mpr hx')).mp
    ((norm_inv (τ x)).symm.trans_lt (hxi.trans_le (min_le_right _ _)))
  have hY : 1 < ‖τ y‖ := (inv_lt_one₀ (norm_pos_iff.mpr hy')).mp
    ((norm_inv (τ y)).symm.trans_lt (hyi.trans_le (min_le_right _ _)))
  let u := nome τ (τ x)
  let v := nome τ (τ y)
  let z := ((τ y)^n/(τ x)^m, τ x*u, τ y*v)
  have hz : dist z (τ b, 1, 1) < ε := by
    change max (dist _ _) (max (dist _ _) (dist _ _)) < ε
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm]
    exact (max_lt hxy (max_lt ((nome_error τ hX).trans_lt hxi) ((nome_error τ hY).trans_lt hyi))).trans_le
      (min_le_left _ _)
  have he : u^m/v^n = f z := by
    change _ = ((τ y)^n / (τ x)^m) * (τ x*u)^m / (τ y*v)^n
    rw [mul_pow, mul_pow]
    field_simp
  obtain ⟨a, k, hak, ha⟩ := (nome_power τ x y hX hY N hN).mp hcor
  refine (nome_power τ x y hX hY _ hD).mpr ⟨m*d, n*d, rfl, ?_⟩
  exact hE hz (nome_spec τ hX).1 (nome_spec τ hX).2.1 (nome_spec τ hY).1 he
    (Nat.pos_of_mul_pos_left (hak.symm ▸ hN)) ha

end
end ZilberPink.Legendre.CM.Tate
