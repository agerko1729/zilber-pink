import ZilberPink.NodeHeckeNorm
import ZilberPink.BoundaryProductEquation

/-!
# Periods above a meromorphic pole

Invert the reciprocal of the modular function in its nome.
At a pole the nome is a power of the local parameter times
an analytic unit. The periods need not be
single-valued holomorphic functions. For equal orders their
difference extends holomorphically across the origin.
-/

namespace ZilberPink.Legendre.CM.Node.Pole

open Filter Set RatioLog
open scoped Topology
noncomputable section

abbrev edge := 𝓝[≠] (0:ℂ)

private def regularJ (v : ℂ) := eisenQ v ^ 2 / unit v + 960*v

private theorem regular_zero : regularJ 0 = 1 := by simp [regularJ,eisenQ_zero,unit_zero]

private theorem regular_analytic : AnalyticAt ℂ regularJ 0 :=
  ((eisenQ_analytic.pow 2).div unit_analytic (by simp [unit_zero])).add (analyticAt_const.mul analyticAt_id)

private theorem J_eq {z : ℂ} (hz : 0 < z.im) : Delta.J z = regularJ (q z)/q z := by
  have h := ratio_eq hz
  rw [ratio,eisen_eq hz,disc_eq hz] at h
  have hn := q_ne z
  have hm : unit (q z) ≠ 0 := right_ne_zero_of_mul ((disc_eq hz) ▸ disc_ne hz)
  unfold regularJ
  field_simp at h ⊢
  linear_combination -h

private theorem inverse : ∃ f : ℂ → ℂ, AnalyticAt ℂ f 0 ∧ f 0 = 0 ∧
    ∀ᶠ t in 𝓝 0, f t = t*regularJ (f t) := by
  let g := fun v : ℂ => v / regularJ v
  have h₀ : g 0 = 0 := zero_div _
  have h : AnalyticAt ℂ g 0 := analyticAt_id.div regular_analytic (by simp [regular_zero])
  have hd : deriv g 0 ≠ 0 := by
    have hh := ((hasDerivAt_id (0:ℂ)).div regular_analytic.differentiableAt.hasDerivAt
      (by simp [regular_zero])).deriv
    change deriv g 0 = _ at hh
    simp [regular_zero] at hh
    rw [hh]
    exact one_ne_zero
  let f := h.hasStrictDerivAt.localInverse _ _ _ hd
  have ha : AnalyticAt ℂ f 0 := by simpa only [h₀] using h.analyticAt_localInverse hd
  have he : f 0 = 0 := by simpa only [h₀] using (h.hasStrictDerivAt.eventually_left_inverse hd).self_of_nhds
  have h' := h.hasStrictDerivAt.eventually_right_inverse hd
  rw [h₀] at h'
  refine ⟨f,ha,he,?_⟩
  have hc : ContinuousAt (fun t => regularJ (f t)) 0 := (regular_analytic.comp_of_eq ha he).continuousAt
  filter_upwards [h',hc.eventually_ne (show regularJ (f 0) ≠ 0 by rw [he,regular_zero];exact one_ne_zero)] with t ht hn
  exact (div_eq_iff hn).mp ht

/-- A pole of positive order n and nonzero initial Laurent coefficient a. -/
def HasPole (X : ℂ → ℂ) (n : ℕ) (a : ℂ) : Prop :=
  0 < n ∧ a ≠ 0 ∧ ∃ E : ℂ → ℂ, AnalyticAt ℂ E 0 ∧ E 0 = a ∧ ∀ᶠ r in edge, E r = X r * r^n

variable {X : ℂ → ℂ} {n : ℕ} {a : ℂ}

private theorem nome_unit (hp : HasPole X n a) :
    ∃ u : ℂ → ℂ, AnalyticAt ℂ u 0 ∧ u 0 = a⁻¹ ∧
      ∀ᶠ r in edge, ∀ z : ℂ, 0 < z.im → q z = r^n*u r → Delta.J z = X r := by
  obtain ⟨hx,h₁,E,ha,he,hval⟩ := hp
  have hn : E 0 ≠ 0 := he.symm ▸ h₁
  let g := fun r : ℂ => r^n / E r
  have hg : AnalyticAt ℂ g 0 := (analyticAt_id.pow _).div ha hn
  have h₀ : g 0 = 0 := by simp [g,hx.ne']
  obtain ⟨f,hf,hf₀,h⟩ := inverse
  let t := fun r => f (g r)
  have ht : AnalyticAt ℂ t 0 := hf.comp_of_eq hg h₀
  have ht₀ : t 0 = 0 := by simp [t,h₀,hf₀]
  let u := fun r => regularJ (t r)/E r
  refine ⟨u,(regular_analytic.comp_of_eq ht ht₀).div ha hn,by simp [u,ht₀,regular_zero,he],?_⟩
  have hlim : Tendsto g edge (𝓝 0) := by
    simpa only [h₀] using hg.continuousAt.tendsto.mono_left (show edge ≤ 𝓝 0 from nhdsWithin_le_nhds)
  filter_upwards [hval,hlim.eventually h,self_mem_nhdsWithin,(ha.continuousAt.eventually_ne hn).filter_mono nhdsWithin_le_nhds]
    with r hE hr hr₀ hr'
  intro z hz hq
  have hq' : q z = t r := by
    change t r = r^n / E r * regularJ (t r) at hr
    rw [hq,show u r = regularJ (t r)/E r from rfl]
    exact (by ring : _ = r^n / E r * regularJ (t r)).trans hr.symm
  have hh : q z*E r = r^n*regularJ (q z) := by
    rw [hq',←eq_div_iff hr']
    exact hr.trans (by unfold g;ring)
  rw [J_eq hz,div_eq_iff (q_ne z)]
  apply mul_left_cancel₀ (pow_ne_zero n (show r ≠ 0 from hr₀))
  rw [hE] at hh
  linear_combination -hh

def period (n : ℕ) (L : ℂ → ℂ) (r : ℂ) := (n:ℂ)*Complex.log r / turn + L r

theorem ordinate (n : ℕ) (L : ℂ → ℂ) (r : ℂ) :
    (period n L r).im = (-(n:ℝ)/(2*Real.pi))*Real.log ‖r‖ + (L r).im := by
  have h := congrArg Complex.re (div_mul_cancel₀ ((n:ℂ)*Complex.log r) turn_ne)
  simp only [Complex.mul_re,turn,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
    mul_zero,mul_one,sub_zero,add_zero,Complex.log_re] at h
  simp only [period,Complex.add_im]
  congr 1
  rw [div_mul_eq_mul_div,eq_div_iff (mul_ne_zero two_ne_zero Real.pi_ne_zero)]
  norm_num at h
  unfold turn
  linarith only [h]

theorem high {n : ℕ} (hn : 0 < n) {L : ℂ → ℂ} (hL : AnalyticAt ℂ L 0) :
    Tendsto (fun r => (period n L r).im) edge atTop := by
  simp_rw [ordinate]
  apply Tendsto.atTop_add _ ((Complex.continuous_im.continuousAt.comp hL.continuousAt).tendsto.mono_left nhdsWithin_le_nhds)
  exact Tendsto.const_mul_atBot_of_neg (div_neg_of_neg_of_pos (neg_neg_of_pos (Nat.cast_pos.mpr hn)) (by positivity))
    (Real.tendsto_log_nhdsGT_zero.comp tendsto_norm_nhdsNE_zero)

theorem slow (n : ℕ) {L : ℂ → ℂ} (hL : AnalyticAt ℂ L 0) :
    Tendsto (fun r => ‖r‖*(period n L r).im) edge (𝓝 0) := by
  have hh : ContinuousAt (fun r : ℂ => ‖r‖*(period n L r).im) 0 := by
    have he (r : ℂ) : ‖r‖*(period n L r).im = (-(n:ℝ)/(2*Real.pi))*(‖r‖*Real.log ‖r‖) + ‖r‖*(L r).im := by
      rw [ordinate];ring
    simp_rw [he]
    exact (continuousAt_const.mul (Real.continuous_mul_log.comp continuous_norm).continuousAt).add
      (continuous_norm.continuousAt.mul (Complex.continuous_im.continuousAt.comp hL.continuousAt))
  simpa only [norm_zero,zero_mul] using hh.tendsto.mono_left (show edge ≤ 𝓝 0 from nhdsWithin_le_nhds)

private theorem nome (n : ℕ) (L : ℂ → ℂ) {r : ℂ} (hr : r ≠ 0) :
    q (period n L r) = r^n*Complex.exp (turn*L r) := by
  rw [q_eq,Function.Periodic.qParam,Complex.ofReal_one,div_one]
  change Complex.exp (turn*period n L r) = _
  rw [period,mul_add,mul_div_cancel₀ _ turn_ne,Complex.exp_add,Complex.exp_nat_mul,Complex.exp_log hr]

structure Lift (X : ℂ → ℂ) (n : ℕ) (a : ℂ) where
  L : ℂ → ℂ
  D : ℂ → ℂ
  hL : AnalyticAt ℂ L 0
  hD : AnalyticAt ℂ D 0
  eL : Complex.exp (turn*L 0) = a⁻¹
  eD : D 0 = a⁻¹
  J_value : ∀ᶠ r in edge, Delta.J (period n L r) = X r
  disc_value : ∀ᶠ r in edge, disc (period n L r) = r^n*D r

theorem HasPole.lift (hp : HasPole X n a) : Nonempty (Lift X n a) := by
  have hx := hp.1
  obtain ⟨u,hu,h₀,h⟩ := nome_unit hp
  have hn : u 0 ≠ 0 := by rw [h₀];exact inv_ne_zero hp.2.1
  let L := fun r => (Complex.log (u r / u 0) + Complex.log (u 0))/turn
  have hL : AnalyticAt ℂ L 0 := by
    apply AnalyticAt.div _ analyticAt_const turn_ne
    apply AnalyticAt.add _ analyticAt_const
    exact (hu.div analyticAt_const hn).clog (by simp [hn])
  have he (r) (hr : u r ≠ 0) : Complex.exp (turn*L r) = u r := by
    unfold L
    rw [mul_div_cancel₀ _ turn_ne,Complex.exp_add,Complex.exp_log (div_ne_zero hr hn),
      Complex.exp_log hn,div_mul_cancel₀ _ hn]
  let t := fun r => r^n*u r
  have ht : AnalyticAt ℂ t 0 := (analyticAt_id.pow _).mul hu
  have ht' : t 0 = 0 := by simp [t,hx.ne']
  let D := fun r => u r * unit (t r)
  have hd : AnalyticAt ℂ D 0 := hu.mul (unit_analytic.comp_of_eq ht ht')
  have hj : ∀ᶠ r in edge, q (period n L r) = t r := by
    filter_upwards [self_mem_nhdsWithin,(hu.continuousAt.eventually_ne hn).filter_mono nhdsWithin_le_nhds] with r hr hu
    rw [nome _ _ hr,he r hu]
  have hp := (high hx hL).eventually (eventually_gt_atTop 0)
  refine ⟨⟨L,D,hL,hd,(he 0 hn).trans h₀,by simp [D,ht',unit_zero,h₀],?_,?_⟩⟩
  · filter_upwards [h,hp,hj] with r h hp hj
    exact h _ hp hj
  filter_upwards [hp,hj] with r hp hj
  rw [disc_eq hp,hj]
  exact mul_assoc _ _ _

end
end ZilberPink.Legendre.CM.Node.Pole

/-!
# Normalizing the relative discriminant

Take a twelfth root of the relative discriminant normalized
by its limiting value. The branch chosen has value 1 at 0.
-/

namespace ZilberPink.Legendre.CM.Node.Pole

open Filter Set RatioLog
open scoped Topology
noncomputable section

private theorem twelfth_root {D : ℂ → ℂ} (hD : AnalyticAt ℂ D 0) (h₀ : D 0 = 1) :
    ∃ θ : ℂ → ℂ, AnalyticAt ℂ θ 0 ∧ θ 0 = 1 ∧ ∀ᶠ r in edge, θ r ^ 12 = D r := by
  obtain ⟨q,hq,h₁,_,he⟩ := ComplexGerms.Arc.power_inverse (by decide : 0 < 12) (one_ne_zero : (1:ℂ) ≠ 0)
  rw [one_pow] at hq h₁ he
  have hh : Tendsto D edge (𝓝 1) := h₀ ▸ hD.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  exact ⟨q ∘ D,hq.comp_of_eq hD h₀,by simp [h₀,h₁],hh.eventually he⟩

/-- After rescaling the periods to equal logarithmic slope, their
difference extends through the pole. The twelfth root of the normalized
multiplier also extends. The limiting ratio R and the exponential of
the limiting period difference may differ. -/
structure Geometry (R : ℂ) where
  z : ℂ → ℂ
  w : ℂ → ℂ
  γ : ℂ → ℂ
  θ : ℂ → ℂ
  analyticγ : AnalyticAt ℂ γ 0
  analyticθ : AnalyticAt ℂ θ 0
  rootθ : θ 0 = 1
  high_z : Tendsto (fun r => (z r).im) edge atTop
  high_w : Tendsto (fun r => (w r).im) edge atTop
  slow_z : Tendsto (fun r => ‖r‖ * (z r).im) edge (𝓝 0)
  diff : ∀ r, γ r = w r - z r

variable {R : ℂ}

def Geometry.ratio (p : Geometry R) (r : ℂ) := p.θ r ^ 12 * R

theorem Geometry.ratio_zero (p : Geometry R) : p.ratio 0 = R := by
  rw [ratio,p.rootθ,one_pow,one_mul]

theorem Geometry.analytic_ratio (p : Geometry R) : AnalyticAt ℂ p.ratio 0 :=
  (p.analyticθ.pow 12).mul analyticAt_const

theorem Geometry.avoids (p : Geometry R) (h : ¬∀ᶠ r in edge, p.ratio r = R) :
    ∀ᶠ r in edge, p.ratio r ≠ p.ratio 0 ∧ p.θ r ≠ 1 := by
  have hn : ∀ᶠ r in edge, p.ratio r ≠ R := by
    apply (p.analytic_ratio.eventually_eq_or_eventually_ne analyticAt_const).resolve_left
    exact fun he => h (he.filter_mono nhdsWithin_le_nhds)
  filter_upwards [hn] with r hr
  exact ⟨by rwa [p.ratio_zero],fun h => hr (by rw [ratio,h,one_pow,one_mul])⟩

/-- Equal pole orders and unweighted discriminant ratio. -/
structure Chart (X Y : ℂ → ℂ) (R : ℂ) extends Geometry R where
  analytic_z : ∀ᶠ r in edge, r ∈ Complex.slitPlane → AnalyticAt ℂ z r
  analytic_w : ∀ᶠ r in edge, r ∈ Complex.slitPlane → AnalyticAt ℂ w r
  turnγ : Complex.exp (turn * γ 0) = R
  J_value : ∀ᶠ r in edge, Delta.J (z r) = X r ∧ Delta.J (w r) = Y r
  disc_value : ∀ᶠ r in edge, disc (w r) / disc (z r) = θ r ^ 12 * R

variable {X Y : ℂ → ℂ} {a b : ℂ} {n : ℕ}

private theorem slit {L : ℂ → ℂ} (hL : AnalyticAt ℂ L 0) :
    ∀ᶠ r in edge, r ∈ Complex.slitPlane → AnalyticAt ℂ (period n L) r := by
  filter_upwards [hL.eventually_analyticAt.filter_mono nhdsWithin_le_nhds] with r h
  intro hr
  exact (((analyticAt_const.mul (analyticAt_id.clog hr)).div analyticAt_const turn_ne).add h)

theorem HasPole.chart (hx : HasPole X n a) (hy : HasPole Y n b) :
    Nonempty (Chart X Y (a/b)) := by
  obtain ⟨u⟩ := hx.lift
  obtain ⟨v⟩ := hy.lift
  let z := period n u.L
  let w := period n v.L
  let γ := fun r => v.L r - u.L r
  let R := a / b
  have hn := hx.2.1
  have hm := hy.2.1
  have hR : R ≠ 0 := div_ne_zero hn hm
  have hγ : Complex.exp (turn * γ 0) = R := by
    unfold γ R
    rw [mul_sub,Complex.exp_sub,v.eL,u.eL,inv_div_inv]
  let D := fun r => (v.D r / u.D r) / R
  have hD : AnalyticAt ℂ D 0 :=
    (v.hD.div u.hD (by rw [u.eD];exact inv_ne_zero hn)).div analyticAt_const hR
  have h₀ : D 0 = 1 := by
    unfold D
    rw [v.eD,u.eD,inv_div_inv,div_self hR]
  obtain ⟨θ,hθ,hθ₀,he⟩ := twelfth_root hD h₀
  let p : Geometry R :=
    ⟨z,w,γ,θ,v.hL.sub u.hL,hθ,hθ₀,high hx.1 u.hL,high hy.1 v.hL,slow _ u.hL,
      by intro r;unfold γ z w period;ring⟩
  refine ⟨⟨p,slit u.hL,slit v.hL,hγ,u.J_value.and v.J_value,?_⟩⟩
  filter_upwards [he,u.disc_value,v.disc_value,self_mem_nhdsWithin] with r hr hu hv hr'
  change disc (period _ _ r) / disc (period _ _ r) = θ r^12 * R
  rw [hr,hu,hv,mul_div_mul_left _ _ (pow_ne_zero n (show r ≠ 0 from hr'))]
  exact (div_mul_cancel₀ _ hR).symm

end
end ZilberPink.Legendre.CM.Node.Pole

/-!
# Weight and slope at a pair of poles

If the source and target have respective pole orders n and m, scale
their periods by m and n. The limiting logarithm then comes from the
leading Laurent coefficients. The weight absorbs the difference of
pole orders in the ratio of discriminants.
-/

namespace ZilberPink.Legendre.CM.Node.Pole

open Filter Set RatioLog
open scoped Topology
noncomputable section

variable {X Y W B : ℂ → ℂ} {n m : ℕ} {a b : ℂ}

private theorem period_scale (m n : ℕ) (L : ℂ → ℂ) (r : ℂ) :
    period (m*n) (fun r => (m:ℂ)*L r) r = (m:ℂ)*period n L r := by
  unfold period;push_cast;ring

theorem HasPole.weighted_geometry (hx : HasPole X n a) (hy : HasPole Y m b)
    (hw : AnalyticAt ℂ W 0) (hw₀ : W 0 ≠ 0) (he : ∀ᶠ r in edge, B r * r^m = r^n * W r)
    (u : Lift X n a) (v : Lift Y m b) :
    ∃ p : Geometry (W 0*a/b/(n:ℂ)^12),
      (∀ r, p.z r = (m:ℂ)*period n u.L r) ∧ (∀ r, p.w r = (n:ℂ)*period m v.L r) ∧
      Complex.exp (turn*p.γ 0) = a^m/b^n ∧
      ∀ᶠ r in edge, (n:ℂ)^12 * p.ratio r = B r * (disc (period m v.L r) / disc (period n u.L r)) := by
  let L := fun r => (m:ℂ)*u.L r
  let M := fun r => (n:ℂ)*v.L r
  have hL : AnalyticAt ℂ L 0 := analyticAt_const.mul u.hL
  have hM : AnalyticAt ℂ M 0 := analyticAt_const.mul v.hL
  let γ := fun r => M r - L r
  have hγ : Complex.exp (turn * γ 0) = a^m/b^n := by
    unfold γ L M
    rw [mul_sub,mul_left_comm turn (n:ℂ),mul_left_comm turn (m:ℂ),Complex.exp_sub,
      Complex.exp_nat_mul,Complex.exp_nat_mul,v.eL,u.eL,inv_pow,inv_pow,inv_div_inv]
  let R := W 0*a/b
  have hR : R ≠ 0 := div_ne_zero (mul_ne_zero hw₀ hx.2.1) hy.2.1
  let D := fun r => W r * (v.D r / u.D r) / R
  have hD : AnalyticAt ℂ D 0 :=
    (hw.mul (v.hD.div u.hD (by rw [u.eD];exact inv_ne_zero hx.2.1))).div analyticAt_const hR
  have h₀ : D 0 = 1 := by
    unfold D
    rw [v.eD,u.eD,inv_div_inv,←mul_div_assoc,div_self hR]
  obtain ⟨θ,hθ,hθ₀,hval⟩ := twelfth_root hD h₀
  let p : Geometry (R/(n:ℂ)^12) :=
    ⟨period (m*n) L,period (n*m) M,γ,θ,hM.sub hL,hθ,hθ₀,
      high (Nat.mul_pos hy.1 hx.1) hL,high (Nat.mul_pos hx.1 hy.1) hM,
      slow _ hL,by intro r;unfold γ period;rw [Nat.mul_comm n];ring⟩
  refine ⟨p,period_scale m n u.L,period_scale n m v.L,hγ,?_⟩
  filter_upwards [hval,u.disc_value,v.disc_value,he,self_mem_nhdsWithin] with r hf hu hv he hr
  have hn : (n:ℂ)^12 ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hx.1.ne')
  change (n:ℂ)^12 * (θ r^12 * (R/(n:ℂ)^12)) = _
  rw [hf,mul_left_comm,mul_div_cancel₀ _ hn,hu,hv]
  unfold D
  rw [div_mul_cancel₀ _ hR,←mul_div_assoc (B r),←mul_assoc (B r),he,mul_assoc (r^n),
    mul_div_mul_left _ _ (pow_ne_zero n (show r ≠ 0 from hr)),mul_div_assoc]

/-- Change of slope from z,w to mz,nw. -/
def rescale (A : MatZ) (m n : ℕ) : MatZ :=
  !![(n:ℤ)*A 0 0,(n:ℤ)*m*A 0 1; A 1 0,(m:ℤ)*A 1 1]

theorem rescale_det (A : MatZ) (m n : ℕ) : (rescale A m n).det = (n:ℤ)*m*A.det := by
  simp [rescale,Matrix.det_fin_two];ring

theorem rescale_row (A : MatZ) (m n : ℕ) (z : ℂ) :
    row (rescale A m n) ((m:ℂ)*z) 1 = m*row A z 1 := by
  simp [rescale,row];ring

theorem rescale_frac (A : MatZ) (hm : 0 < m) (n : ℕ) (z : ℂ) :
    frac (rescale A m n) ((m:ℂ)*z) = n*frac A z := by
  have h : row (rescale A m n) ((m:ℂ)*z) 0 = m*((n:ℂ)*row A z 0) := by
    simp [rescale,row];ring
  rw [frac,rescale_row,h,mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr hm.ne'),frac,mul_div_assoc]

end
end ZilberPink.Legendre.CM.Node.Pole

/-!
# The trace of an isogeny at the cusp

A putative exact algebraic approximation forces two roots of
a real quadratic equation to be conjugate. Their distance then
records the imaginary part of the period.
-/

namespace ZilberPink.Legendre.CM.Node.Pole

noncomputable section
variable {A : MatZ} {z : ℂ} {N : ℕ}

def trace (A : MatZ) := A 0 0 + A 1 1

theorem displacement (ha : A.det = N) (hp : 0 < N) (hz : 0 < z.im) :
    (A 1 0:ℂ)*(frac A z-z) = trace A - row A z 1 - (N:ℂ)/row A z 1 := by
  have hn := row_ne (show 0 < A.det by rw [ha];exact_mod_cast hp) hz
  unfold frac
  field_simp
  have h := congrArg (fun i : ℤ => (i:ℂ)) ha
  simp only [Matrix.det_fin_two,Int.cast_sub,Int.cast_mul,Int.cast_natCast] at h
  simp only [row,trace,Int.cast_add]
  linear_combination -h

theorem row_size (ha : A.det = N) (hp : 0 < N) (hz : 1 ≤ z.im)
    (hw : z.im ≤ 2*(frac A z).im) :
    ‖row A z 1‖ ≤ 2*(N:ℝ) ∧ |(A 1 0:ℝ)| ≤ 2*(N:ℝ) ∧ ‖(N:ℂ)/row A z 1‖ ≤ N := by
  let u := row A z 1
  have hz' := zero_lt_one.trans_le hz
  have hu : u ≠ 0 := row_ne (show 0 < A.det by rw [ha];exact_mod_cast hp) hz'
  have hN : (1:ℝ) ≤ N := by exact_mod_cast hp
  have hi : |(A 1 0:ℝ)| * z.im ≤ ‖u‖ := by
    have hh := Complex.abs_im_le_norm u
    simpa [u,row,Complex.mul_im,abs_mul,abs_of_pos hz'] using hh
  have hl : 1 ≤ ‖u‖ := by
    by_cases h : A 1 0 = 0
    · have hn : A 1 1 ≠ 0 := fun hh => hu (by simp [u,row,h,hh])
      unfold u
      rw [row,h,Int.cast_zero,zero_mul,zero_add,Complex.norm_intCast]
      exact_mod_cast Int.one_le_abs hn
    have hn : (1:ℝ) ≤ |(A 1 0:ℝ)| := by exact_mod_cast Int.one_le_abs h
    exact (one_le_mul_of_one_le_of_one_le hn hz).trans hi
  have ht : ‖u‖ ≤ 2*(N:ℝ) := by
    rw [frac_im,ha,Int.cast_natCast,←Complex.sq_norm,←mul_div_assoc,le_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hu))] at hw
    have h : ‖u‖^2 ≤ 2*(N:ℝ) := by
      apply le_of_mul_le_mul_right _ hz'
      exact (by linarith only [hw] : ‖u‖^2*z.im ≤ 2*(N:ℝ)*z.im)
    nlinarith only [h,hl]
  refine ⟨ht,((le_mul_of_one_le_right (abs_nonneg _) hz).trans hi).trans ht,?_⟩
  rw [norm_div,Complex.norm_natCast]
  exact div_le_self (by positivity) hl

private theorem root_distance {a b : ℂ} (ha : a.im ≠ 0)
    (hs : (a+b).im = 0) (hp : (a*b).im = 0) : ‖a-b‖ = 2*|a.im| := by
  rw [Complex.add_im] at hs
  rw [Complex.mul_im,show b.im = -a.im by linarith only [hs]] at hp
  have hr : a.re = b.re := mul_right_cancel₀ ha (by linarith only [hp])
  have hh : a-b = ((2*a.im:ℝ):ℂ)*Complex.I := by
    apply Complex.ext <;> simp [Complex.mul_im,Complex.mul_re,hr]
    linarith only [hs]
  rw [hh,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_two]

private theorem im_diff (a b : ℂ) : |a.im| - |b.im| ≤ ‖a-b‖ :=
  (abs_sub_abs_le_abs_sub a.im b.im).trans (Complex.abs_im_le_norm (a-b))

theorem exact_comparison {y : ℝ} (hy : 4 ≤ y) {c l : ℤ} (hc : c ≠ 0) {a b θ γ γ₀ : ℂ}
    (hi : (θ*a).im = c*y) (hp : (a*(θ*b)).im = 0)
    (hγ : (c:ℂ)*γ = l-θ*a-b) (h₀ : (c:ℂ)*γ₀ = l-a-θ*b) (hr : γ₀.im = 0)
    (ha : ‖θ*a-a‖ ≤ 1) (hb : ‖θ*b-b‖ ≤ 1) :
    y*‖θ-1‖ ≤ ‖γ-γ₀‖ ∧ ‖γ-γ₀‖ ≤ 4*y*‖θ-1‖ := by
  let u := |(c:ℝ)| * y
  have hc' : 1 ≤ |(c:ℝ)| := by exact_mod_cast Int.one_le_abs hc
  have hu : 4 ≤ u := hy.trans (le_mul_of_one_le_left (by linarith) hc')
  have hi' : |(θ*a).im| = u := by rw [hi,abs_mul,abs_of_pos (show 0 < y by linarith)]
  have hmin := (im_diff (θ*a) a).trans ha
  have hmax := (im_diff a (θ*a)).trans ((norm_sub_rev _ _).le.trans ha)
  rw [hi'] at hmin hmax
  have hn : a.im ≠ 0 := abs_pos.mp (by linarith only [hmin,hu])
  have hs : (a+θ*b).im = 0 := by
    have h : a+θ*b = l-(c:ℂ)*γ₀ := by linear_combination h₀
    rw [h]
    simp [Complex.mul_im,hr]
  have hh := root_distance hn hs hp
  have hlow := norm_sub_norm_le (a-θ*b) (a-b)
  have hhigh := norm_sub_norm_le (a-b) (a-θ*b)
  rw [show a-θ*b-(a-b) = b-θ*b by ring,norm_sub_rev b,hh] at hlow
  rw [show a-b-(a-θ*b) = θ*b-b by ring,hh] at hhigh
  have hl : u ≤ ‖a-b‖ := by linarith only [hlow,hmin,hu,hb]
  have hh' : ‖a-b‖ ≤ 4*u := by linarith only [hhigh,hmax,hu,hb]
  have he : (c:ℂ)*(γ-γ₀) = (b-a)*(θ-1) := by linear_combination hγ-h₀
  have hv := congrArg norm he
  rw [norm_mul,norm_mul,Complex.norm_intCast,norm_sub_rev b a] at hv
  constructor
  · apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le hc')
    rw [hv,←mul_assoc]
    exact mul_le_mul_of_nonneg_right hl (norm_nonneg _)
  apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le hc')
  rw [hv,←mul_assoc,mul_left_comm _ 4]
  exact mul_le_mul_of_nonneg_right hh' (norm_nonneg _)

end
end ZilberPink.Legendre.CM.Node.Pole
