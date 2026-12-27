import ZilberPink.AndreModularBranch
import ZilberPink.CommonPole.RationalGerms

/-!
# The first nonzero Taylor coefficient of the modular invariant

The sixth power of the normalized derivative divided by the modular
discriminant is a rational polynomial in the shifted invariant. At an
algebraic value the order of ramification divides six, and a power of
the first coefficient is an algebraic multiple of the discriminant.
-/

/-!
## Rational dependence of the modular derivative on the invariant

A level-one invariant with a rational Laurent expansion at the cusp
is a polynomial in j over ℚ. We apply this to the weight-zero
quotient of the sixth power of the normalized derivative by Δ.
-/

namespace ZilberPink.Legendre.CM.Node

open Filter Function
open scoped Topology MatrixGroups
noncomputable section

private theorem modular_j : Modular Andre.j :=
  ⟨fun z hz => (Delta.modular_J.analytic z hz).add analyticAt_const,
    fun z hz => by rw [Andre.j, Andre.j, Delta.modular_J.inv z hz],
    fun z hz => by rw [Andre.j, Andre.j, Delta.modular_J.shift z hz]⟩

private def cuspNumerator (t : ℂ) := eisenQ t^2 / unit t + 1728*t

private theorem rational_numerator : RationalGerm cuspNumerator := by
  have hj := RationalGerm.of_rat eisenQ_analytic eisenQ_rational
  exact ((hj.pow 2).div rational_unit (by simp [unit_zero])).add
    ((RationalGerm.const (by exact_mod_cast (natCast_mem rationalField 1728))).mul RationalGerm.var)

private theorem numerator_zero : cuspNumerator 0 = 1 := by
  simp [cuspNumerator, unit_zero, eisenQ_zero]

private theorem j_eq {z : ℂ} (hz : 0 < z.im) : Andre.j z = cuspNumerator (q z) / q z := by
  have h := ratio_eq hz
  rw [ratio, eisen_eq hz, disc_eq hz] at h
  unfold cuspNumerator Andre.j
  rw [add_div, div_div, mul_comm (unit _), mul_div_cancel_right₀ _ (q_ne z), h]
  ring

theorem j_not_locally_constant {u : ℂ} (hu : 0 < u.im) :
    ¬ ∀ᶠ z in 𝓝 u, Andre.j z = Andre.j u := by
  intro he
  have ha : AnalyticOnNhd ℂ Andre.j {z : ℂ | 0 < z.im} := modular_j.analytic
  have hh := ha.eqOn_of_preconnected_of_eventuallyEq (fun _ _ => analyticAt_const)
    (convex_halfSpace_im_gt 0).isPreconnected hu he
  have ht : Tendsto (fun z => Andre.j u * q z) cusp (𝓝 1) := by
    rw [← numerator_zero]
    refine (rational_numerator.analytic.continuousAt.tendsto.comp q_limit).congr' ?_
    filter_upwards [cusp_pos] with z hz
    rw [←show Andre.j z = Andre.j u from hh hz, j_eq hz, div_mul_cancel₀ _ (q_ne z)]
    rfl
  exact one_ne_zero (tendsto_nhds_unique ht (by simpa using q_limit.const_mul (Andre.j u)))

private theorem polynomial_of_rational {f g : ℂ → ℂ} {n : ℕ}
    (hf : Modular f) (hg : RationalGerm g) (he : ∀ᶠ z in cusp, q z^n * f z = g (q z)) :
    ∃ P : Polynomial ℚ, P.natDegree ≤ n ∧
      ∀ z : ℂ, 0 < z.im → Polynomial.aeval (Andre.j z) P = f z := by
  induction n generalizing f g with
  | zero =>
    obtain ⟨c, hc⟩ := hg.value
    have ht : Tendsto f cusp (𝓝 (g 0)) :=
      (hg.analytic.continuousAt.tendsto.comp q_limit).congr'
        (he.mono fun z hz => by simpa using hz.symm)
    exact ⟨Polynomial.C c, by simp, fun z hz => by rw [Polynomial.aeval_C, hf.constant ht z hz, hc]⟩
  | succ n ih =>
    obtain ⟨c, hc⟩ := hg.value
    let r := fun t => g t - g 0 * cuspNumerator t ^ (n+1)
    have hr : RationalGerm r := hg.sub ((RationalGerm.const hg.value).mul (rational_numerator.pow _))
    have h₀ : r 0 = 0 := by simp [r, numerator_zero]
    have hh : ∀ᶠ z in cusp,
        q z ^ n * (f z - g 0 * Andre.j z ^ (n+1)) = dslope r 0 (q z) := by
      filter_upwards [he, cusp_pos] with z he hz
      have hd := sub_smul_dslope r 0 (q z)
      simp only [sub_zero, h₀, smul_eq_mul] at hd
      have hj := (eq_div_iff (q_ne z)).mp (j_eq hz)
      apply mul_left_cancel₀ (q_ne z)
      rw [hd]
      unfold r
      rw [←he, ←hj, mul_pow, pow_succ]
      ring
    obtain ⟨P, hP, hv⟩ := ih (hf.subtractPower modular_j (g 0) (n+1)) hr.tail hh
    open Polynomial in
    refine ⟨C c * X^(n+1) + P, (natDegree_add_le ..).trans (max_le
      ((natDegree_C_mul_le ..).trans_eq (natDegree_X_pow _)) (hP.trans (Nat.le_succ _))), fun z hz => ?_⟩
    rw [map_add, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, hv z hz, hc]
    ring

private theorem deriv_change (A : SL(2, ℤ)) {z : ℂ} (hz : 0 < z.im) :
    deriv Andre.j (frac A z) = (row A z 1)^2 * deriv Andre.j z := by
  have hd : 0 < (A : MatZ).det := by rw [A.property]; norm_num
  have hr := row_ne hd hz
  have h (i) : HasDerivAt (fun t => row A t i) (A i 0:ℂ) z := by
    simpa [row] using ((hasDerivAt_id z).const_mul (A i 0:ℂ)).add_const (A i 1:ℂ)
  have he : (A 0 0:ℂ) * (A 1 1:ℂ) - A 0 1 * (A 1 0:ℂ) = 1 := by
    exact_mod_cast (Matrix.det_fin_two (A:MatZ)).symm.trans A.property
  have ha : HasDerivAt (frac A) (1/(row A z 1)^2) z :=
    ((h 0).div (h 1) hr).congr_deriv (by unfold row; congr 1; linear_combination he)
  have hf := (modular_j.analytic _ (frac_pos hd hz)).differentiableAt.hasDerivAt.comp z ha
  have hg : Andre.j =ᶠ[𝓝 z] Andre.j ∘ frac A := by
    filter_upwards [Complex.continuous_im.continuousAt.eventually (lt_mem_nhds hz)] with v hv
    exact (modular_j.frac A hv).symm
  rw [(hf.congr_of_eventuallyEq hg).deriv]
  field_simp

private def modularDerivative (z : ℂ) := (deriv Andre.j z / κ)^6 / disc z

private theorem modular_derivative : Modular modularDerivative := by
  refine modular_of_action (fun z hz => ((modular_j.analytic z hz).deriv.div_const.pow 6).div
    (lift_analytic CuspForm.discriminant hz) (disc_ne hz)) ?_
  intro g z hz
  have hg : 0 < (g : MatZ).det := by rw [g.property]; exact zero_lt_one
  rw [modularDerivative, modularDerivative, deriv_change g hz, disc_action g hz,
    mul_div_assoc, mul_pow, ←pow_mul]
  exact mul_div_mul_left _ _ (pow_ne_zero 12 (row_ne hg hz))

private def derivativeNumerator (t : ℂ) := (t * deriv cuspNumerator t - cuspNumerator t)^6 / unit t

private theorem rational_derivative : RationalGerm derivativeNumerator :=
  (((RationalGerm.var.mul rational_numerator.derivative).sub rational_numerator).pow 6).div
    rational_unit (by simp [unit_zero])

private theorem derivative_eq :
    ∀ᶠ z in cusp, q z^7 * modularDerivative z = derivativeNumerator (q z) := by
  filter_upwards [cusp_pos, q_limit.eventually rational_numerator.analytic.eventually_analyticAt]
    with z hz hg
  have hl : HasDerivAt q (q z * κ) z := by
    rw [show q = fun t => Complex.exp (κ*t) from funext q_exp]
    simpa using ((hasDerivAt_id' z).const_mul κ).cexp
  have he : Andre.j =ᶠ[𝓝 z] fun t => cuspNumerator (q t) / q t := by
    filter_upwards [Complex.continuous_im.continuousAt.eventually (lt_mem_nhds hz)] with v hv
    exact j_eq hv
  have hq := q_ne z
  have hn : unit (q z) ≠ 0 := right_ne_zero_of_mul ((disc_eq hz) ▸ disc_ne hz)
  have ha := ((hg.differentiableAt.hasDerivAt.comp z hl).div hl hq).congr_of_eventuallyEq he
  have hd : deriv Andre.j z / κ = (q z * deriv cuspNumerator (q z) - cuspNumerator (q z)) / q z := by
    rw [ha.deriv, comp_apply]
    field_simp [κ_ne]
  rw [modularDerivative, hd, disc_eq hz, derivativeNumerator, div_pow]
  field_simp

theorem exists_derivative_polynomial :
    ∃ P : Polynomial ℚ, P ≠ 0 ∧ P.natDegree ≤ 7 ∧ ∀ z : ℂ, 0 < z.im →
      (deriv Andre.j z / κ)^6 = Polynomial.aeval (Andre.j z) P * disc z := by
  obtain ⟨P, hp, h⟩ := polynomial_of_rational modular_derivative rational_derivative derivative_eq
  refine ⟨P, ?_, hp, fun z hz => ((eq_div_iff (disc_ne hz)).mp (h z hz)).symm⟩
  intro he
  have hn : derivativeNumerator 0 ≠ 0 := by simp [derivativeNumerator, numerator_zero, unit_zero]
  obtain ⟨z, ⟨hz, hd⟩, hn⟩ := ((cusp_pos.and derivative_eq).and
    (q_limit.eventually (rational_derivative.analytic.continuousAt.eventually_ne hn))).exists
  rw [←h z hz, he, map_zero, mul_zero] at hd
  exact hn hd.symm

end
end ZilberPink.Legendre.CM.Node

/-!
## The leading coefficient of j at an algebraic value

Comparing orders in the modular derivative equation shows that
the local degree e divides six. After normalization by 2πi,
the leading coefficient to the power 6/e is an algebraic
multiple of the discriminant, including at elliptic points.
-/

namespace ZilberPink.Legendre.CM.Node

open Filter Polynomial
open scoped Topology
noncomputable section

private theorem factor_rational {P : Polynomial ℚ} (hp : P ≠ 0)
    {b : ℂ} (hb : IsAlgebraic ℚ b) :
    ∃ (m : ℕ) (H : ℂ → ℂ), AnalyticAt ℂ H b ∧ H b ≠ 0 ∧ IsAlgebraic ℚ (H b) ∧
      ∀ z : ℂ, aeval z P = (z-b)^m * H z := by
  let K := algebraicClosure ℚ ℂ
  let a : K := ⟨b, mem_algebraicClosure_iff.mpr hb⟩
  let R := P.map (algebraMap ℚ K)
  obtain ⟨T, hT, hn⟩ := R.exists_eq_pow_rootMultiplicity_mul_and_not_dvd (Polynomial.map_ne_zero hp) a
  let H := fun z : ℂ => aeval z T
  have he : H b = (T.eval a : K) := by
    change aeval (algebraMap K ℂ a) T = algebraMap K ℂ (T.eval a)
    rw [aeval_def, eval₂_at_apply]
  have hh : H b ≠ 0 := by
    rw [he]
    exact_mod_cast (show T.eval a ≠ 0 from fun h => hn (dvd_iff_isRoot.mpr h))
  refine ⟨rootMultiplicity a R, H, ?_, hh, he.symm ▸ mem_algebraicClosure_iff.mp (T.eval a).property, fun z => ?_⟩
  · simpa only [H, aeval_def, eval₂_eq_eval_map, Algebra.algebraMap_self, Polynomial.map_id, id_eq] using
      (analyticAt_id (𝕜:=ℂ) (z:=b)).aeval_polynomial (T.map (algebraMap K ℂ))
  have hR : aeval z P = aeval z R := by
    rw [aeval_def, aeval_def, show R = P.map _ from rfl, eval₂_map, ←IsScalarTower.algebraMap_eq ℚ K ℂ]
  conv_lhs => rw [hR, hT, map_mul, map_pow, map_sub, aeval_X, aeval_C]
  rfl

private theorem leading_unique {u : ℂ} {n m : ℕ} {f g : ℂ → ℂ}
    (hf : AnalyticAt ℂ f u) (hg : AnalyticAt ℂ g u) (hn : f u ≠ 0) (hm : g u ≠ 0)
    (he : ∀ᶠ z in 𝓝 u, (κ * (z-u))^n * f z = (κ * (z-u))^m * g z) :
    n = m ∧ f u = g u := by
  have order {k : ℕ} {v : ℂ → ℂ} (hv : AnalyticAt ℂ v u) (hn : v u ≠ 0) :
      analyticOrderAt (fun z => (κ * (z-u))^k * v z) u = k := by
    have ha : AnalyticAt ℂ (fun z => (κ * (z-u))^k * v z) u :=
      ((analyticAt_const.mul (analyticAt_id.sub analyticAt_const)).pow k).mul hv
    refine ha.analyticOrderAt_eq_natCast.mpr ⟨fun z => κ^k*v z, analyticAt_const.mul hv,
      mul_ne_zero (pow_ne_zero _ κ_ne) hn, .of_forall fun z => ?_⟩
    simp only [smul_eq_mul, mul_pow]
    ring
  have hj : n = m := ENat.coe_inj.mp ((order hf hn).symm.trans ((analyticOrderAt_congr he).trans (order hg hm)))
  subst m
  have hh : f =ᶠ[𝓝[≠] u] g := by
    filter_upwards [he.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z h hz
    exact mul_left_cancel₀ (pow_ne_zero _ (mul_ne_zero κ_ne (sub_ne_zero.mpr hz))) h
  exact ⟨rfl, tendsto_nhds_unique (hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    ((hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' hh.symm)⟩

private theorem j_factor {u : ℂ} (hu : 0 < u.im) :
    ∃ (e : ℕ) (g : ℂ → ℂ), 0 < e ∧ AnalyticAt ℂ g u ∧ g u ≠ 0 ∧
      ∀ᶠ z in 𝓝 u, Andre.j z - Andre.j u = (κ * (z-u))^e * g z := by
  have hj : AnalyticAt ℂ (fun z => Andre.j z - Andre.j u) u :=
    ((Delta.modular_J.analytic u hu).add analyticAt_const).sub analyticAt_const
  obtain ⟨n, g, hg, hg₀, he⟩ := hj.exists_eventuallyEq_pow_smul_nonzero_iff.mpr
    (by simpa only [sub_eq_zero] using j_not_locally_constant hu)
  have hn : n ≠ 0 := by
    intro hn
    have hh := he.self_of_nhds
    simp only [hn, sub_self, pow_zero, one_smul] at hh
    exact hg₀ hh.symm
  refine ⟨n, fun t => g t / κ^n, Nat.pos_of_ne_zero hn, hg.div_const,
    div_ne_zero hg₀ (pow_ne_zero _ κ_ne), ?_⟩
  filter_upwards [he] with z hz
  rw [hz, smul_eq_mul, mul_pow]
  field_simp [κ_ne]

private theorem derivative_factor {u : ℂ} {e : ℕ} {g : ℂ → ℂ}
    (he : 0 < e) (hg : AnalyticAt ℂ g u)
    (hh : ∀ᶠ z in 𝓝 u, Andre.j z - Andre.j u = (κ * (z-u))^e * g z) :
    ∃ B : ℂ → ℂ, AnalyticAt ℂ B u ∧ B u = e * g u ∧
      ∀ᶠ z in 𝓝 u, deriv Andre.j z / κ = (κ * (z-u))^(e-1) * B z := by
  let B := fun z => e * g z + (z-u) * deriv g z
  have hB : AnalyticAt ℂ B u :=
    (analyticAt_const.mul hg).add ((analyticAt_id.sub analyticAt_const).mul hg.deriv)
  refine ⟨B, hB, by simp [B], ?_⟩
  filter_upwards [hg.eventually_analyticAt, hh.eventually_nhds] with z hz hb
  have hj : Andre.j =ᶠ[𝓝 z] fun t => (κ * (t-u))^e * g t + Andre.j u :=
    hb.mono fun _ h => sub_eq_iff_eq_add.mp h
  have hd : HasDerivAt (fun t : ℂ => κ * (t-u)) κ z := by
    simpa using ((hasDerivAt_id' z).sub_const u).const_mul κ
  have hw := ((hd.pow e).mul hz.differentiableAt.hasDerivAt).add_const (Andre.j u)
  rw [(hw.congr_of_eventuallyEq hj).deriv]
  have ht : (κ * (z-u))^e = (κ * (z-u))^(e-1) * (κ * (z-u)) := by
    rw [←pow_succ, Nat.sub_add_cancel he]
  dsimp only [Pi.pow_apply, B]
  rw [ht, div_eq_iff κ_ne]
  ring

/-- Local degree of j and algebraicity of the normalized leading coefficient. -/
theorem exists_leading_unit {u : ℂ} (hu : 0 < u.im) (ha : IsAlgebraic ℚ (Andre.j u)) :
    ∃ e : ℕ, 0 < e ∧ e ∣ 6 ∧ ∃ (g : ℂ → ℂ) (c : ℂ),
      AnalyticAt ℂ g u ∧ g u ≠ 0 ∧ c ≠ 0 ∧ IsAlgebraic ℚ c ∧
      g u ^ (6/e) = c * disc u ∧
      ∀ᶠ z in 𝓝 u, Andre.j z - Andre.j u = (κ * (z-u))^e * g z := by
  obtain ⟨P, hP, _, hp⟩ := exists_derivative_polynomial
  obtain ⟨m, H, hH, hn, hal, hh⟩ := factor_rational hP ha
  obtain ⟨e, g, he, hg, hg₀, hj⟩ := j_factor hu
  obtain ⟨B, hB, hB₀, hd⟩ := derivative_factor he hg hj
  have hen : (e : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr he.ne'
  have hbn : B u ≠ 0 := hB₀.trans_ne (mul_ne_zero hen hg₀)
  have hj' : AnalyticAt ℂ Andre.j u := (Delta.modular_J.analytic u hu).add analyticAt_const
  have hD : AnalyticAt ℂ disc u := lift_analytic CuspForm.discriminant hu
  have h := leading_unique (n:=(e-1)*6) (m:=e*m) (hB.pow 6) (((hg.pow m).mul (hH.comp hj')).mul hD)
    (pow_ne_zero _ hbn) (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hg₀) hn) (disc_ne hu))
  obtain ⟨hm, h₀⟩ := h (by
    filter_upwards [hd, hj, Complex.continuous_im.continuousAt.eventually (lt_mem_nhds hu)] with z hd hj hz
    have hv := hp z hz
    rw [hd, hh, hj, mul_pow _ (B z), mul_pow _ (g z), ←pow_mul, ←pow_mul] at hv
    simpa only [Pi.pow_apply, Pi.mul_apply, Function.comp_apply, mul_assoc] using hv)
  change B u ^ 6 = g u ^ m * H (Andre.j u) * disc u at h₀
  rw [hB₀, mul_pow] at h₀
  have h6 : e * (6-m) = 6 := by
    rw [Nat.mul_sub_left_distrib, ←hm]
    omega
  have hm6 : m ≤ 6 := by
    by_contra! h'
    rw [Nat.sub_eq_zero_of_le h'.le, mul_zero] at h6
    contradiction
  have hk : 6 / e = 6 - m := by
    conv_lhs => rw [← h6, Nat.mul_div_cancel_left _ he]
  let c := H (Andre.j u) / (e : ℂ)^6
  have hc : IsAlgebraic ℚ c :=
    mem_algebraicClosure_iff.mp ((algebraicClosure ℚ ℂ).div_mem (mem_algebraicClosure_iff.mpr hal)
      (pow_mem (natCast_mem (algebraicClosure ℚ ℂ) e) 6))
  refine ⟨e, he, ⟨_, h6.symm⟩, g, c, hg, hg₀, div_ne_zero hn (pow_ne_zero _ hen), hc, ?_, hj⟩
  unfold c
  rw [hk, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ hen)]
  apply mul_left_cancel₀ (pow_ne_zero m hg₀)
  rw [←mul_assoc, ←pow_add, Nat.add_sub_of_le hm6, mul_comm (g u ^ 6), h₀, mul_assoc]

/-- Raising the difference to the complementary exponent gives a common order
six, independent of ramification at the marked point. -/
theorem exists_leading {u : ℂ} (hu : 0 < u.im) (ha : IsAlgebraic ℚ (Andre.j u)) :
    ∃ e : ℕ, 1 ≤ e ∧ e ∣ 6 ∧ ∃ c : ℂ, c ≠ 0 ∧ IsAlgebraic ℚ c ∧ ∃ F : ℂ → ℂ,
      AnalyticAt ℂ F u ∧ F u = c * disc u ∧
      ∀ᶠ p in 𝓝 u, (Andre.j p - Andre.j u)^e = (κ * (p-u))^6 * F p := by
  obtain ⟨e, he, hd, g, c, hg, _, hc, ha, h₀, h⟩ := exists_leading_unit hu ha
  have hh : e * (6/e) = 6 := Nat.mul_div_cancel' hd
  have hn : 1 ≤ 6/e := Nat.div_pos (Nat.le_of_dvd (by decide) hd) he
  refine ⟨6/e, hn, ⟨e, hh.symm.trans (mul_comm ..)⟩, c, hc, ha, fun z => g z ^ (6/e), hg.pow _, h₀, ?_⟩
  filter_upwards [h] with z hz
  rw [hz, mul_pow, ←pow_mul, hh]

end
end ZilberPink.Legendre.CM.Node
