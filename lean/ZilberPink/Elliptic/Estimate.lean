import ZilberPink.Elliptic.Norm
import ZilberPink.Elliptic.Reduction
import ZilberPink.Elliptic.Separation

/-!
# Polynomial bound on the least positive Hecke determinant

The main term is `ZilberPink.Legendre.IsogenyHeight.fieldEstimate`.
The proof assembles the analytic estimates and the uniform separation
theorem, deduces a trivariate identity and applies the determinant
bound in `ZilberPink.Elliptic.Reduction`. The arithmetic consequences
for variations are in `ZilberPink.Elliptic.Consequences`.

## Analytic size of a marked elliptic isogeny

The denominator row can have large integral entries. Near the
period slope their contribution to the third speed is bounded
independently of the isogeny degree.
-/

namespace ZilberPink.Schneider.Curve

open Filter Legendre Legendre.CM Metric
open scoped Topology
noncomputable section

private theorem im_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, 0 < z.im →
    z.im ≤ C + Real.log (max 1 ‖Delta.J z‖) := by
  obtain ⟨C,hC,h⟩ := Delta.estimate_cusp 0
  simp only [add_zero] at h
  obtain ⟨Y,hY⟩ := eventually_atTop.mp (eventually_comap.mp h)
  let B := max Y (Real.log (1+C))
  have hb : 0 ≤ B := (Real.log_nonneg (by linarith : 1 ≤ 1+C)).trans (le_max_right ..)
  refine ⟨B,hb,fun z hz => ?_⟩
  let x := max 1 ‖Delta.J z‖
  have hx : 1 ≤ x := le_max_left ..
  rcases le_total z.im Y with hu | hu
  · exact (hu.trans (le_max_left ..)).trans (le_add_of_nonneg_right (Real.log_nonneg hx))
  have hv := (abs_le.mp (hY z.im hu z rfl)).1
  have hh : Real.exp (2*Real.pi*z.im) ≤ (1+C)*x := by
    have hc := le_mul_of_one_le_right hC hx
    have ht : ‖Delta.J z‖ ≤ x := le_max_right ..
    linarith only [hv,hc,ht]
  have he := Real.log_le_log (Real.exp_pos _) hh
  rw [Real.log_exp,Real.log_mul (by positivity) (by positivity)] at he
  have hp := le_mul_of_one_le_left hz.le (show 1 ≤ 2*Real.pi by linarith [Real.two_le_pi])
  exact hp.trans (he.trans (add_le_add (le_max_right Y _) le_rfl))

private theorem scale_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ D : Curve, D.Normalized →
    Real.posLog ‖D.w‖ ≤ C + 6 * D.tau.im + Real.log (max 1 ‖Delta.J D.tau‖) := by
  obtain ⟨C,hC,h⟩ := Node.discSize_bounds
  refine ⟨|Real.log (2*C)|,abs_nonneg _,fun D hD => ?_⟩
  have ht : 0 < D.tau.im := D.positive
  have hd := norm_ne_zero_iff.mpr (Node.disc_ne ht)
  have hw : 0 < ‖D.w‖ := norm_pos_iff.mpr D.hw
  let x := max 1 ‖Delta.J D.tau‖
  have hx : 1 ≤ x := le_max_left ..
  have hi : ‖D.w‖^12 * Real.pi^12 = D.tau.im^6 * (Node.discSize D.tau)⁻¹ := by
    rw [←norm_pow,hD.scale,norm_inv,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos Real.pi_pos,Node.discSize]
    field_simp
  have hp : 1 ≤ Real.pi := one_le_two.trans Real.two_le_pi
  have hj : 1 + ‖Delta.J D.tau‖ ≤ 2*x := by
    linarith only [hx,show ‖Delta.J D.tau‖ ≤ x from le_max_right ..]
  have hb : ‖D.w‖^12 ≤ D.tau.im^6 * ((2*C)*x) := by
    calc
      _ ≤ ‖D.w‖^12 * Real.pi^12 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hp)
      _ = _ := hi
      _ ≤ D.tau.im^6 * (C*(1+‖Delta.J D.tau‖)) :=
        mul_le_mul_of_nonneg_left (h _ ht).2 (by positivity)
      _ ≤ D.tau.im^6 * (C*(2*x)) := by gcongr
      _ = _ := by ring
  have he := Real.log_le_log (pow_pos hw _) hb
  rw [Real.log_pow,Real.log_mul (by positivity) (by positivity),Real.log_pow,
    Real.log_mul (by positivity) (by positivity)] at he
  simp only [Nat.cast_ofNat] at he
  have hl := Real.log_nonneg hx
  change max 0 (Real.log ‖D.w‖) ≤ |Real.log (2*C)| + 6*D.tau.im + Real.log x
  refine max_le (by positivity) ?_
  linarith only [he,Real.log_le_sub_one_of_pos ht,le_abs_self (Real.log (2*C)),abs_nonneg (Real.log (2*C)),hl,ht]

/-- The exponent is absolute. Only the real part needs to be bounded
for this estimate at one period. -/
theorem period_bounds : ∃ e : ℕ, ∀ (K : IntermediateField ℚ ℂ) [NumberField K]
    (x : K) (D : Curve), (x:ℂ) = Delta.J D.tau → D.Normalized → |D.tau.re| ≤ 1 →
    5 + ‖D.tau‖ ≤ (1+parameterCost x)^e ∧ Real.posLog ‖D.w‖ ≤ (1+parameterCost x)^e := by
  obtain ⟨C,hC,hc⟩ := im_bound
  obtain ⟨F,hF,hf⟩ := scale_bound
  let A := 7+6*C+F
  obtain ⟨n,hn⟩ := exists_nat_gt A
  have hb : (n:ℝ) ≤ (2:ℝ)^n := by exact_mod_cast (Nat.lt_two_pow_self (n:=n)).le
  refine ⟨n+1,?_⟩
  intro K _ x D hx hD hr
  have hk := one_le_parameterCost x
  have hj : Real.log (max 1 ‖Delta.J D.tau‖) ≤ parameterCost x := by
    rw [←hx]
    have h := max_le (Height.one_le_mulHeight₁ x) (HeightBox.norm_embedding_le_mulHeight₁ (algebraMap K ℂ) x)
    exact (Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left ..)) h).trans
      (le_add_of_nonneg_left (Nat.cast_nonneg _))
  have ht : 0 < D.tau.im := D.positive
  have hg := hc _ ht
  have hi := Complex.norm_le_abs_re_add_abs_im D.tau
  rw [abs_of_pos ht] at hi
  have hp : A + 7*parameterCost x ≤ (1+parameterCost x)^(n+1) := by
    have ha : A ≤ (1+parameterCost x)^n :=
      hn.le.trans (hb.trans (pow_le_pow_left₀ (by norm_num) (by linarith) _))
    have hv : 7 ≤ A := by unfold A; linarith
    calc
      _ ≤ A + A * parameterCost x := by gcongr
      _ = A * (1+parameterCost x) := by ring
      _ ≤ _ := by rw [pow_succ]; gcongr
  unfold A at hp
  constructor
  · linarith only [hp,hg,hj,hk,hr,hi,hC,hF]
  linarith only [hp,hg,hj,hf D hD]

theorem denominator_speed_bound {A : MatZ} {z : ℂ} (hA : 0 < A.det) (hz : 1/2 ≤ z.im) :
    ‖(A 1 0:ℂ) / CM.row A z 1‖ ≤ 2 := by
  have hp : 0 < z.im := by linarith
  have he := Complex.abs_im_le_norm (CM.row A z 1)
  have hi : (CM.row A z 1).im = (A 1 0:ℝ)*z.im := by simp [CM.row,Complex.mul_im]
  rw [hi,abs_mul,abs_of_pos hp] at he
  rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr (row_ne hA hp)),Complex.norm_intCast]
  linarith only [he,mul_le_mul_of_nonneg_left hz (abs_nonneg (A 1 0:ℝ))]

variable {D E : Curve} {u v α β s : ℂ} {ε B : ℝ}

private theorem ray_geometry
    (hD : 5 + ‖D.tau‖ ≤ B ∧ Real.posLog ‖D.w‖ ≤ B)
    (hE : 5 + ‖E.tau‖ ≤ B ∧ Real.posLog ‖E.w‖ ≤ B)
    (hr : |D.tau.re| ≤ 1) (hi : 1/2 ≤ D.tau.im) (hr' : |E.tau.re| ≤ 1) (hi' : 1/2 ≤ E.tau.im)
    (hd : ε ≤ infDist u D.L.lattice) (hd' : ε ≤ infDist v E.L.lattice)
    (hu : ‖u‖ ≤ 1+‖D.tau‖) (hv : ‖v‖ ≤ 1+‖E.tau‖) (hs : ‖s-D.tau‖ ≤ 2)
    (he : α+β*D.tau=1) (hb : ‖β‖ ≤ 2) : RayBounds D E u v α β s ε B := by
  have hB : 5 ≤ B := (le_add_of_nonneg_right (norm_nonneg _)).trans hD.1
  refine ⟨by linarith,hr,hi,hr',hi',hD.2,hE.2,hd,hd',by linarith only [hu,hD.1],
    by linarith only [hv,hE.1],?_,?_⟩
  · linarith only [hs,hD.1,norm_sub_norm_le s D.tau]
  rw [show α+β*s = 1 + β*(s-D.tau) by rw [←he]; ring]
  have hk := norm_add_le 1 (β*(s-D.tau))
  rw [norm_one,norm_mul] at hk
  linarith only [hk,mul_le_mul hb hs (norm_nonneg _) (by norm_num),hB]

/-- The constants do not depend on the choice of denominator row. -/
theorem isogeny_ray_bounds : ∃ e : ℕ, ∀ (K : IntermediateField ℚ ℂ) [NumberField K]
    (x y : K) (D E : Curve) (A : MatZ) (u v : ℂ) (ε : ℝ),
    (x:ℂ) = Delta.J D.tau → (y:ℂ) = Delta.J E.tau → D.Normalized → E.Normalized →
    |D.tau.re| ≤ 1 → 1/2 ≤ D.tau.im → |E.tau.re| ≤ 1 → 1/2 ≤ E.tau.im →
    0 < A.det → ε ≤ infDist u D.L.lattice → ε ≤ infDist v E.L.lattice →
    ‖u‖ ≤ 1+‖D.tau‖ → ‖v‖ ≤ 1+‖E.tau‖ → ∀ s : ℂ, ‖s-D.tau‖ ≤ 2 →
    RayBounds D E u v ((A 1 1:ℂ)/CM.row A D.tau 1) ((A 1 0:ℂ)/CM.row A D.tau 1)
      s ε ((parameterCost x + parameterCost y)^e) := by
  obtain ⟨e,h⟩ := period_bounds
  refine ⟨e,?_⟩
  intro K _ x y D E A u v ε hx hy hD hE hr hi hr' hi' hA hd hd' hu hv s hs
  have h₁ := h K x D hx hD hr
  have h₂ := h K y E hy hE hr'
  have hx' := one_le_parameterCost x
  have hy' := one_le_parameterCost y
  have hu' : (1+parameterCost x)^e ≤ (parameterCost x + parameterCost y)^e :=
    pow_le_pow_left₀ (by linarith) (by linarith) _
  have hv' : (1+parameterCost y)^e ≤ (parameterCost x + parameterCost y)^e :=
    pow_le_pow_left₀ (by linarith) (by linarith) _
  exact ray_geometry ⟨h₁.1.trans hu',h₁.2.trans hu'⟩ ⟨h₂.1.trans hv',h₂.2.trans hv'⟩
    hr hi hr' hi' hd hd' hu hv hs (IsogenyHeight.speed_relation hA D.positive) (denominator_speed_bound hA hi)

/-- Geometry for the two-variable Schneider estimate. -/
theorem self_ray_bounds : ∃ e : ℕ, ∀ (K : IntermediateField ℚ ℂ) [NumberField K]
    (x : K) (D : Curve) (u : ℂ) (ε : ℝ), (x:ℂ) = Delta.J D.tau → D.Normalized →
    |D.tau.re| ≤ 1 → 1/2 ≤ D.tau.im → ε ≤ infDist u D.L.lattice → ‖u‖ ≤ 1+‖D.tau‖ →
    ∀ s : ℂ, ‖s-D.tau‖ ≤ 2 → RayBounds D D u u 1 0 s ε ((1+parameterCost x)^e) := by
  obtain ⟨e,h⟩ := period_bounds
  refine ⟨e,?_⟩
  intro K _ x D u ε hx hD hr hi hd hu s hs
  have hb := h K x D hx hD hr
  exact ray_geometry hb hb hr hi hr hi hd hd hu hu hs (by simp) (by simp)

end
end ZilberPink.Schneider.Curve

/-!
## Vanishing at every order from uniform period separation

Choose one auxiliary polynomial using the initial arithmetic budget.
At a higher order we enlarge the budget without replacing the polynomial.
The analytic gain dominates the arithmetic cost for that order.
-/

namespace ZilberPink.Schneider.Curve

open Filter CauchyJet Real
noncomputable section

variable {D E : Curve} {u v α β : ℂ} {K : Type} [Field K] {σ : K →+* ℂ}
    {T : RayInput K}

private theorem zero_of_poly (hs : T.Realizes σ D E u v α β)
    (hu : u ∉ D.L.lattice) (hv : v ∉ E.L.lattice)
    {L j : ℕ} {c : Table L} (h : T.poly c j = 0) (s : ℂ) :
    coefficient (D.ray E c u v α β s) j = 0 := by
  have he := hs.poly_eval hu hv c s j
  rw [h,Polynomial.eval₂_zero] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (pow_ne_zero _ D.hw)

private theorem coeff_bound {c : ℤ} {H b : ℕ} (h : |c| ≤ 2^(H*b^2)) :
    ‖(c:ℂ)‖ ≤ exp ((H:ℝ)*(b:ℝ)^2) := by
  have hn : ‖(c:ℂ)‖ ≤ (2:ℝ)^(H*b^2) := by
    rw [Complex.norm_intCast]
    exact_mod_cast h
  refine hn.trans ?_
  rw [show (H:ℝ)*(b:ℝ)^2 = (H*b^2:ℕ)* (1:ℝ) by push_cast; ring, exp_nat_mul]
  exact pow_le_pow_left₀ (by positivity) (by linarith only [add_one_le_exp 1]) _

private theorem gain_margin {b : ℕ} (hb : 512 ≤ b) (e : ℕ) :
    (b:ℝ)^e ≤ gain (b^(e+16)) / (8*(b:ℝ)^4) := by
  have hb' : (512:ℝ) ≤ b := by exact_mod_cast hb
  rw [le_div_iff₀ (by positivity)]
  have h₁ : 8 ≤ (b:ℝ)^12 :=
    (show (8:ℝ) ≤ b by linarith).trans (le_self_pow₀ (by linarith) (by decide))
  calc
    _ ≤ (b:ℝ)^e*((b:ℝ)^12*(b:ℝ)^4) := by gcongr
    _ = (b^(e+16):ℕ) := by rw [Nat.cast_pow,pow_add,← pow_add]
    _ ≤ _ := le_gain (one_le_pow₀ (by omega))

/-- The only transcendence input is a polynomial separation bound
for approximants of polynomial degree and logarithmic size. -/
theorem jets_of_separation (ε : ℝ) (hε : 0 < ε) (e : ℕ) :
    ∃ k : ℕ, ∀ᶠ b : ℕ in atTop, ∀ {D E : Curve} {u v α β : ℂ}
      {K : IntermediateField ℚ ℂ} [NumberField K] {σ : K →+* ℂ} {T : RayInput K} {a : ℕ},
      T.Realizes σ D E u v α β → T.Cleared a b → Module.finrank ℚ K ≤ b →
      u ∉ D.L.lattice → v ∉ E.L.lattice → α+β*D.tau = 1 →
      (∀ s : ℂ, ‖s-D.tau‖ ≤ 2 → RayBounds D E u v α β s ε b) →
      (∀ m : ℕ, b ≤ m → ∀ (γ : ℂ) (d : ℕ), (d:ℝ) ≤ 2048*Module.finrank ℚ Precision.Gaussian.field*(m:ℝ)^4 →
        RatioLog.Bounded γ d d → exp (-((m:ℝ)^e)) < ‖γ-D.tau‖) →
      ∃ c : Table (b^k), c ≠ 0 ∧ ∀ s j, iteratedDeriv j (D.ray E c u v α β s) 0 = 0 := by
  let t := (e+16)*7
  obtain ⟨A,hA⟩ := uniform_slope_disk ε hε
  obtain ⟨b₀,h₀⟩ := exists_nat_ge A
  refine ⟨2*t+6,?_⟩
  filter_upwards [eventually_ge_atTop 512, eventually_ge_atTop b₀,
    Parameters.initial_room t, Parameters.later_room t] with b hb hb' hi hl
  intro D E u v α β K _ σ T a h hT hK hu hv hdir hsize hsep
  let L := Parameters.degree t b
  let J := Parameters.order t b
  have hr := Parameters.kernel_room t (show 2 ≤ b by omega)
  have hL : L+1 ≤ J := (Nat.le_mul_of_pos_right _ (show 0 < b^t by positivity)).trans hr.1
  have hr' : 6*Module.finrank ℚ K*J^2 < (L+1)^3 :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 6 hK)).trans_lt hr.2.2
  obtain ⟨c,hc,hc',hj⟩ := h.exists_auxiliary hu hv hT hi.2 hr'
  have hpoly (H : ℕ) : T.poly c H = 0 := by
    induction H using Nat.strong_induction_on with | h H ih =>
    by_cases hlt : H < J
    · exact hj H hlt
    have hJ := le_of_not_gt hlt
    have hLH := hL.trans hJ
    by_contra hp
    obtain ⟨m,hbm,hm,hroom⟩ := hl H hJ
    let n := m^(e+16)
    have hm' := hb.trans hbm
    have hn : m^16 ≤ n := Nat.pow_le_pow_right (by omega) (by omega)
    have hn' : m^8 ≤ n := (Nat.pow_le_pow_right (by omega) (by decide : 8 ≤ 16)).trans hn
    have hroom' : (L+1)*n^7 ≤ H := by simpa only [n,← pow_mul] using hroom
    have hk : RayInput.jetBudget L J b + 3 ≤ H*m^2 :=
      (RayInput.jetBudget_le hb hL).trans (Nat.mul_le_mul hJ (Nat.pow_le_pow_left hbm _))
    have hcoeff (i j k) : |c i j k| ≤ 2^(H*m^2) :=
      (hc' i j k).trans (pow_le_pow_right₀ (by norm_num) hk)
    have hbounds (s : ℂ) (hs : ‖s-D.tau‖ ≤ 2) : RayBounds D E u v α β s ε m :=
      (hsize s hs).mono (Nat.cast_le.mpr hbm)
    obtain ⟨p,hp',hsp,he⟩ := h.norm_jet hu hv (hT.mono hbm) hm' (hK.trans hbm) hLH hm
      hcoeff (hbounds D.tau (by simp)).scale₁ hp
    have hv' := hA c (by omega : 16 ≤ m) (h₀.trans (Nat.cast_le.mpr (hb'.trans hbm))) hn' hroom'
      (fun i j k => coeff_bound (hcoeff i j k)) hbounds hdir (fun s j hh => zero_of_poly h hu hv (ih j hh) s)
    obtain ⟨γ,d,hd,hγ,hd'⟩ := approximation_of_disk hm' hn (by omega : 0 < H) hp' hsp (t := D.tau) (by
      intro s hs
      obtain ⟨hz,hsmall⟩ := hv' s hs
      exact (he s hz).trans (mul_le_mul_of_nonneg_right hsmall (exp_pos _).le))
    exact (hsep m hbm γ d hd' hγ).not_ge (hd.trans
      (exp_le_exp.mpr (neg_le_neg (gain_margin hm' e))))
  refine ⟨c,hc,fun s j => ?_⟩
  have hj := zero_of_poly h hu hv (hpoly j) s
  rw [coefficient,smul_eq_mul] at hj
  exact (mul_eq_zero.mp hj).resolve_left (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))

end
end ZilberPink.Schneider.Curve

/-!
## A polynomial isogeny estimate for Legendre parameters

The arithmetic estimate uses the least Hecke determinant and the
degree and absolute logarithmic heights of the two parameters.
It allows arbitrary number fields and includes CM pairs.

Classical isogeny estimates are due to Masser and Wüstholz,
with explicit bounds by Gaudron and Rémond. Here the proof
uses the period formulation and gives no explicit exponent.
-/

namespace ZilberPink.Legendre.IsogenyHeight

open Filter CM Schneider
noncomputable section

/-- Rounding and a fixed lower threshold cost at most a fixed power. -/
private theorem round_budget (N : ℕ) {x : ℝ} (hx : 2 ≤ x) :
    ∃ b : ℕ, N ≤ b ∧ x ≤ b ∧ (b:ℝ) ≤ x^(N+2) := by
  let b := max N ⌈x⌉₊
  have h₁ : 1 ≤ x := le_trans (by norm_num) hx
  refine ⟨b,le_max_left ..,(Nat.le_ceil x).trans (Nat.cast_le.mpr (le_max_right ..)),?_⟩
  rw [show (b:ℝ) = max (N:ℝ) (⌈x⌉₊:ℕ) by unfold b; rw [Nat.cast_max]]
  refine max_le ?_ ?_
  · have h : (N:ℝ) ≤ (2:ℝ)^N := by exact_mod_cast (show N ≤ 2^N from Nat.lt_two_pow_self.le)
    exact (h.trans (pow_le_pow_left₀ (by norm_num) hx N)).trans (pow_le_pow_right₀ h₁ (by omega))
  have h : (⌈x⌉₊:ℝ) ≤ x^2 := (Nat.ceil_lt_add_one (by linarith : 0 ≤ x)).le.trans
    (by nlinarith only [hx])
  exact h.trans (pow_le_pow_right₀ h₁ (by omega))

/-- A polynomial degree bound for the trivariate auxiliary identity. -/
theorem jetEstimate : JetEstimate := by
  obtain ⟨ε,hε,center⟩ := uniform_center
  obtain ⟨p,hp⟩ := Curve.arithmetic_ray_input
  obtain ⟨q,hq⟩ := Curve.isogeny_ray_bounds
  obtain ⟨e,he⟩ := Curve.uniform_algebraic_separation
  obtain ⟨k,hk⟩ := Curve.jets_of_separation ε hε e
  obtain ⟨b₀,h₀⟩ := eventually_atTop.mp ((he ε hε).and hk)
  let m := p+q+1
  refine ⟨((b₀+2)*m)*k,?_⟩
  intro K _ x y D E N A hx hy hD hE hr hi hr' hi' hN hA ht
  have hpos : 0 < A.det := hA.symm ▸ Nat.cast_pos.mpr hN
  obtain ⟨u,hu,hu',du⟩ := center D hr hi hD.scale
  obtain ⟨v,hv,hv',dv⟩ := center E hr' hi' hE.scale
  let U := parameterCost x + parameterCost y + Real.log N
  have hlog : 0 ≤ Real.log (N:ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  have h₁ := one_le_parameterCost x
  have h₂ := one_le_parameterCost y
  have hU : 2 ≤ U := by unfold U; linarith
  obtain ⟨b,hb₀,hb,hUB⟩ := round_budget b₀ hU
  have hb' : 2 ≤ b := by exact_mod_cast hU.trans hb
  let B := b^m
  have hbm : b ≤ B := Nat.le_self_pow (by unfold m; omega) _
  have hbp : b^p ≤ B := Nat.pow_le_pow_right (by omega) (by unfold m; omega)
  have hbq : (parameterCost x + parameterCost y)^q ≤ (B:ℝ) := by
    have hq' : b^q ≤ B := Nat.pow_le_pow_right (by omega) (by unfold m; omega)
    have ht' : parameterCost x + parameterCost y ≤ (b:ℝ) := (le_add_of_nonneg_right hlog).trans hb
    exact (pow_le_pow_left₀ (by linarith) ht' _).trans (by exact_mod_cast hq')
  obtain ⟨F,hF,T,a,hd,hclear,hreal⟩ := hp K x y D E u.z v.z N A b hD hE hx hy
    u.regular v.regular hu hv hN hA ht hr hi hi' hb
  have hg := hq K x y D E A u.z v.z ε hx hy hD hE hr hi hr' hi' hpos du dv hu' hv'
  have hX : parameterCost x ≤ (B:ℝ) := by
    have ht' := hb.trans (Nat.cast_le.mpr hbm)
    unfold U at ht'
    linarith only [ht',h₂,hlog]
  obtain ⟨c,hc,hall⟩ := (h₀ B (hb₀.trans hbm)).2 hreal (hclear.mono hbp) (hd.trans hbp)
    u.regular v.regular (speed_relation hpos D.positive) (fun s hs => (hg s hs).mono hbq) (by
      intro d hd'
      have hh : (B:ℝ) ≤ d := Nat.cast_le.mpr hd'
      exact (h₀ d ((hb₀.trans hbm).trans hd')).1 K x D u hx hD (hX.trans hh) hu
        (fun s hs => (hg s hs).left_self.mono (hbq.trans hh)))
  refine ⟨u,v,B^k,c,?_,hc,hall⟩
  change (↑(B^k):ℝ) ≤ U^(((b₀+2)*m)*k)
  rw [Nat.cast_pow,show B = b^m from rfl, Nat.cast_pow, pow_mul, pow_mul]
  exact pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) hUB _) _

/-- Bound the least match index by a polynomial in the relative
parameter costs. Unmatched pairs have index zero. -/
theorem fieldEstimate : FieldEstimate := fieldEstimate_of_jets jetEstimate

theorem determinantBound : DeterminantBound :=
  determinantBound_iff_fieldEstimate.mpr fieldEstimate

/-- The arithmetic height comparison on the two-dimension-drop
locus of the Legendre cube. The height budget depends on the point. -/
theorem cube_comparison (z : cube.X) :
    cubic.V.ArithmeticPointComparison z {x | cubic.V.pointOrbitRank x + 2 ≤
      cubic.V.data.a (whole cube.X)} :=
  (fieldEstimate_iff_comparison z).mp fieldEstimate

end
end ZilberPink.Legendre.IsogenyHeight
