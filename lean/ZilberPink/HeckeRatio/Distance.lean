import ZilberPink.HeckeRatio.Germs
import ZilberPink.HeckeRatio.Logarithm
import ZilberPink.HeckeRatio.Parameter

/-!
# The algebraic approximation at a common pole

The estimates are uniform over the isogeny matrix. If its lower
left entry is nonzero, the trace produces an approximation to
a fixed logarithm. In the range of small errors we exclude exact
rational equality by comparing orders of vanishing.
-/

namespace ZilberPink.Legendre.CM.Node.Pole

open Filter Set RatioLog
open scoped Topology
noncomputable section

private theorem linear_bound {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ r in edge, ‖f r-f 0‖ ≤ C*‖r‖ := by
  let C := ‖dslope f 0 0‖+1
  have h := (analytic_dslope hf).continuousAt.norm.tendsto.eventually (gt_mem_nhds (lt_add_one _))
  refine ⟨C,le_add_of_nonneg_left (norm_nonneg _),?_⟩
  filter_upwards [h.filter_mono nhdsWithin_le_nhds] with r hr
  rw [←sub_smul_dslope f 0 r,sub_zero,norm_smul,mul_comm]
  exact mul_le_mul_of_nonneg_right hr.le (norm_nonneg _)

variable {R : ℂ} {p : Geometry R} {r : ℂ} {M : ℝ}

structure Control (p : Geometry R) (M : ℝ) (r : ℂ) : Prop where
  pos : 1 ≤ M
  high : 4 ≤ (p.z r).im
  compare : (p.z r).im ≤ 2*(p.w r).im
  large : 1/2 ≤ ‖p.θ r‖
  ratio : ‖p.ratio r - p.ratio 0‖ ≤ M*‖r‖
  gamma : ‖p.γ r - p.γ 0‖ ≤ M*‖r‖
  theta : ‖p.θ r-1‖ ≤ M*‖r‖
  size : ‖p.γ r‖ ≤ M
  excludes : p.θ r ≠ 1 → ¬((p.z r).im * ‖p.θ r-1‖ ≤ ‖p.γ r-p.γ 0‖ ∧
    ‖p.γ r-p.γ 0‖ ≤ 4*(p.z r).im*‖p.θ r-1‖)

theorem Geometry.control (p : Geometry R) : ∃ M, 1 ≤ M ∧ ∀ᶠ r in edge, Control p M r := by
  obtain ⟨a,ha,h⟩ := linear_bound p.analytic_ratio
  obtain ⟨b,_,h'⟩ := linear_bound p.analyticγ
  obtain ⟨c,_,h''⟩ := linear_bound p.analyticθ
  let M := max (max a b) (max c (‖p.γ 0‖+1))
  have hM : 1 ≤ M := ha.trans ((le_max_left ..).trans (le_max_left ..))
  have hv := p.analyticγ.continuousAt.norm.tendsto.eventually (gt_mem_nhds (lt_add_one _))
  have ht := p.analyticθ.continuousAt.norm.tendsto.eventually (lt_mem_nhds
    (show (1:ℝ)/2 < ‖p.θ 0‖ by rw [p.rootθ,norm_one];norm_num))
  have he := exclude_log (f:=fun r => p.γ r-p.γ 0) (g:=fun r => p.θ r-1)
    (p.analyticγ.sub analyticAt_const) (p.analyticθ.sub analyticAt_const) p.high_z p.slow_z
  refine ⟨M,hM,?_⟩
  filter_upwards [h,h',h'',hv.filter_mono nhdsWithin_le_nhds,ht.filter_mono nhdsWithin_le_nhds,he,
    p.high_z.eventually (eventually_ge_atTop 4),p.high_w.eventually (eventually_ge_atTop M)]
    with r h h' h'' hv ht he hz hw
  have hv' : ‖p.γ r‖ ≤ M := hv.le.trans ((le_max_right ..).trans (le_max_right ..))
  have hw' : (p.z r).im ≤ 2*(p.w r).im := by
    have hh := (Complex.abs_im_le_norm (p.γ r)).trans hv'
    rw [p.diff,Complex.sub_im] at hh
    linarith only [hw,(abs_le.mp hh).1]
  rw [p.rootθ] at h''
  have hh {a b : ℝ} (h : a ≤ b) := mul_le_mul_of_nonneg_right h (norm_nonneg r)
  exact ⟨hM,hz,hw',ht.le,h.trans (hh ((le_max_left ..).trans (le_max_left ..))),
    h'.trans (hh ((le_max_right ..).trans (le_max_left ..))),
    h''.trans (hh ((le_max_left ..).trans (le_max_right ..))),hv',fun h => he (sub_ne_zero.mpr h)⟩

variable {A : MatZ} {N : ℕ}

theorem Control.sizes (h : Control p M r) (ha : A.det = N) (hN : 0 < N)
    (hw : p.w r = frac A (p.z r)) :
    |(A 1 0:ℝ)| ≤ 8*(M+1)*N ∧ |(trace A:ℝ)| ≤ 8*(M+1)*N ∧
      (A 1 0 = 0 → |(A 1 1:ℝ)| ≤ 8*(M+1)*N) := by
  have hh := h.high
  have hM := h.pos
  have hp : 0 ≤ (N:ℝ) := by positivity
  obtain ⟨hu,hc,hb⟩ := row_size ha hN (show 1 ≤ (p.z r).im by linarith) (hw ▸ h.compare)
  have he := displacement ha hN (show 0 < (p.z r).im by linarith)
  rw [←hw,←p.diff] at he
  let u := row A (p.z r) 1
  have hl : (trace A:ℂ) = ((A 1 0:ℂ)*p.γ r + u) + (N:ℂ)/u := by
    unfold u;linear_combination -he
  have hv : |(trace A:ℝ)| ≤ |(A 1 0:ℝ)| * ‖p.γ r‖ + ‖u‖ + ‖(N:ℂ)/u‖ := by
    rw [←Complex.norm_intCast,hl]
    have hj := norm_add_le ((A 1 0:ℂ)*p.γ r) u
    rw [norm_mul,Complex.norm_intCast] at hj
    exact (norm_add_le _ _).trans (add_le_add_left hj _)
  have hi := mul_le_mul hc h.size (norm_nonneg _) (by positivity)
  have h₂ : 2*(N:ℝ) ≤ 8*(M+1)*N := mul_le_mul_of_nonneg_right (by linarith) hp
  refine ⟨hc.trans h₂,?_,fun he => ?_⟩
  · unfold u at hv
    nlinarith only [hu,hb,hv,hi,hM,hp]
  rw [row,he,Int.cast_zero,zero_mul,zero_add,Complex.norm_intCast] at hu
  exact hu.trans h₂

def Geometry.root (p : Geometry R) (r : ℂ) (A : MatZ) := row A (p.z r) 1 / p.θ r

def Geometry.approx (p : Geometry R) (r : ℂ) (A : MatZ) (N : ℕ) :=
  ((trace A:ℂ) - p.root r A - (N:ℂ)/p.root r A)/(A 1 0:ℂ)

theorem Control.eq_root (h : Control p M r) {u : ℂ}
    (he : u * row A (p.z r) 1 ^ 12 = (N:ℂ)^12 * p.ratio r) :
    p.root r A ^ 12 * u = (N:ℂ)^12 * R := by
  have ht : p.θ r ≠ 0 := norm_pos_iff.mp ((by norm_num : (0:ℝ)<1/2).trans_le h.large)
  rw [Geometry.root,div_pow,div_mul_eq_mul_div,div_eq_iff (pow_ne_zero _ ht),
    mul_comm _ u,he,Geometry.ratio]
  ring

theorem Geometry.eq_ratio (p : Geometry R) (hp : 0 < N) {u : ℂ}
    (he : u * row A (p.z r) 1 ^ 12 = (N:ℂ)^12 * p.ratio r) (hc : A 1 0 = 0) :
    u*((A 1 1:ℂ)/N)^12 = p.ratio r := by
  rw [row,hc,Int.cast_zero,zero_mul,zero_add] at he
  rw [div_pow,←mul_div_assoc,he,mul_div_cancel_left₀ _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne'))]

theorem Control.approx_error (h : Control p M r) (ha : A.det = N) (hN : 0 < N)
    (hw : p.w r = frac A (p.z r)) (hc : A 1 0 ≠ 0) (hθ : p.θ r ≠ 1) :
    ‖p.approx r A N-p.γ 0‖ ≤ 8*(M+1)*N*‖r‖ ∧
      ((p.γ 0).im = 0 → p.approx r A N = p.γ 0 → 1 ≤ 8*(M+1)*N*‖r‖) := by
  have hh := h.high
  have hM := h.pos
  have hp : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hc' : (1:ℝ) ≤ |(A 1 0:ℝ)| := by exact_mod_cast Int.one_le_abs hc
  let z := p.z r
  let t := p.θ r
  let u := row A z 1
  let a := p.root r A
  let b := (N:ℂ)/u
  obtain ⟨hu,_,hb⟩ := row_size ha hN (show 1 ≤ (p.z r).im by linarith) (hw ▸ h.compare)
  change ‖u‖ ≤ 2*(N:ℝ) at hu
  change ‖b‖ ≤ N at hb
  have ht : 0 < ‖t‖ := (by norm_num : (0:ℝ)<1/2).trans_le h.large
  have hu' : u ≠ 0 := row_ne (show 0 < A.det by rw [ha];exact_mod_cast hN) (show 0 < z.im by exact lt_of_lt_of_le (by norm_num) hh)
  have het : t*a = u := mul_div_cancel₀ _ (norm_pos_iff.mp ht)
  have he : t*b = (N:ℂ)/a := by
    change t*((N:ℂ)/u) = (N:ℂ)/(u/t)
    rw [div_div_eq_mul_div];ring
  have ha' : ‖a‖ ≤ 4*(N:ℝ) := by
    change ‖u/t‖ ≤ _
    rw [norm_div,div_le_iff₀ ht]
    exact hu.trans (by nlinarith only [hp,show 1/2 ≤ ‖t‖ from h.large])
  have hg : (A 1 0:ℂ)*p.γ r = trace A - t*a-b := by
    rw [p.diff,hw,het]
    exact displacement ha hN (by linarith)
  have hf : (A 1 0:ℂ)*p.approx r A N = trace A - a-t*b := by
    rw [he,Geometry.approx,mul_div_cancel₀ _ (Int.cast_ne_zero.mpr hc)]
  have he' : (A 1 0:ℂ)*(p.approx r A N-p.γ r) = (t-1)*(a-b) := by linear_combination hf-hg
  have hprod (x : ℂ) (hx : ‖x‖ ≤ 5*(N:ℝ)) : ‖(t-1)*x‖ ≤ 5*M*N*‖r‖ := by
    rw [norm_mul]
    exact (mul_le_mul h.theta hx (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hd : 5*M*(N:ℝ)*‖r‖ + M*‖r‖ ≤ 8*(M+1)*N*‖r‖ := by
    rw [←add_mul]
    exact mul_le_mul_of_nonneg_right (by nlinarith only [hp,hM]) (norm_nonneg _)
  constructor
  · have hx := hprod (a-b) ((norm_sub_le a b).trans (by linarith))
    rw [←he',norm_mul,Complex.norm_intCast] at hx
    have hy := (le_mul_of_one_le_left (norm_nonneg _) hc').trans hx
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add hy h.gamma).trans hd)
  intro hreal heq
  by_contra! hneg
  have hv (x : ℂ) (hx : ‖x‖ ≤ 5*(N:ℝ)) : ‖t*x-x‖ ≤ 1 := by
    rw [show t*x-x = (t-1)*x by ring]
    exact (hprod x hx).trans ((le_add_of_nonneg_right (by positivity)).trans (hd.trans hneg.le))
  have hi : (t*a).im = (A 1 0:ℝ)*(p.z r).im := by
    rw [het]
    simp [u,z,row,Complex.mul_im]
  have hreal' : (a*(t*b)).im = 0 := by
    rw [mul_left_comm,←mul_assoc,het,show b = (N:ℂ)/u from rfl,mul_div_cancel₀ _ hu']
    simp
  rw [heq] at hf
  exact h.excludes hθ (exact_comparison hh hc hi hreal' hg hf hreal (hv a (by linarith)) (hv b (by linarith)))

end
end ZilberPink.Legendre.CM.Node.Pole

/-!
# Archimedean separation

In the upper triangular case the normalized multiplier approaches an
algebraic limit. Otherwise the trace approximates a logarithm. Exact
rational equality would contradict the orders of vanishing at the pole.
The estimate depends on the arithmetic cost of the multiplier, and is
invariant under changing the two period representatives.
-/

namespace ZilberPink.Legendre.CM.Node.Pole

open Filter Set RatioLog
open scoped Topology
noncomputable section

variable {X Y : ℂ → ℂ} {R : ℂ}

/-- Bounds for the two algebraic parameters used in separation. -/
def ParameterCost (R u : ℂ) (N : ℕ) (L H : ℝ) : Prop :=
  ∀ (c l : ℤ), |(c:ℝ)| ≤ L*N → |(l:ℝ)| ≤ L*N →
    ∃ k : ℕ, (k:ℝ) ≤ H ∧ Bounded (u*((l:ℂ)/N)^12) k k ∧
      ∀ α : ℂ, α^12*u = (N:ℂ)^12*R → Bounded (((l:ℂ)-α-N/α)/c) k k

theorem Geometry.radius (p : Geometry R) (hal : IsAlgebraic ℚ R)
    (hγ : IsAlgebraic ℚ (Complex.exp (turn*p.γ 0))) (ha : ¬∀ᶠ r in edge, p.ratio r = R) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ H : ℝ, 0 ≤ H → ∃ (C : ℝ) (e : ℕ), 1 ≤ C ∧
      ∀ᶠ r in edge, ∀ (N : ℕ) (A : MatZ) (v : ℝ) (u : ℂ), 0 < N → A.det = N →
        frac A (p.z r) = p.w r → u * row A (p.z r) 1 ^ 12 = (N:ℂ)^12 * p.ratio r →
        1 ≤ v → Real.log N ≤ v → ParameterCost R u N L (H*v) →
        Real.log ‖r⁻¹‖ ≤ C*v^e := by
  obtain ⟨M,hM,hm⟩ := p.control
  let L := 8*(M+1)
  have hL : 1 ≤ L := by unfold L;linarith
  refine ⟨L,hL,fun H hH => ?_⟩
  obtain ⟨C,e,hC,hg⟩ := (logarithm_measure hγ).cost L H hL hH
  obtain ⟨D,f,hD,hr⟩ := (algebraic_measure (γ:=p.ratio 0) (p.ratio_zero.symm ▸ hal)).cost L H hL hH
  refine ⟨max C D,max e f,hC.trans (le_max_left ..),?_⟩
  filter_upwards [p.avoids ha,hm,self_mem_nhdsWithin] with r ha hm hr'
  intro N A v u hN hA hw' hv hu hn' h
  obtain ⟨hc,hl,hl'⟩ := hm.sizes hA hN hw'.symm
  have upp (a : ℝ) (n : ℕ) (hl : a ≤ max C D) (he : n ≤ max e f) :
      a*v^n ≤ max C D*v^(max e f) := by
    exact mul_le_mul hl (pow_le_pow_right₀ hu he) (by positivity) (by positivity)
  by_cases hc₀ : A 1 0 = 0
  · obtain ⟨k,hk,hb,_⟩ := h _ _ hc (hl' hc₀)
    rw [p.eq_ratio hN hv hc₀] at hb
    have hM' : M ≤ L*N := (show M ≤ L by unfold L;linarith).trans
      (le_mul_of_one_le_right (by linarith) (by exact_mod_cast hN))
    have hb' := hm.ratio.trans (mul_le_mul_of_nonneg_right hM' (norm_nonneg _))
    exact (hr hr' hN hu hn' hk hb hb' (fun he => (ha.1 he).elim)).trans
      (upp _ _ (le_max_right ..) (le_max_right ..))
  obtain ⟨k,hk,_,hb⟩ := h _ _ hc hl
  have hr₁ := hm.eq_root hv
  have hβ : Bounded (p.approx r A N) k k := hb _ hr₁
  obtain ⟨hh,h'⟩ := hm.approx_error hA hN hw'.symm hc₀ ha.2
  have hh' (he : p.approx r A N = p.γ 0) : 1 ≤ L*N*‖r‖ := by
    have ha := he ▸ hβ.algebraic
    obtain ⟨q,hq⟩ := rational_of_algebraic_turn hγ ha
    exact h' (by rw [←hq];simp) he
  exact (hg hr' hN hu hn' hk hβ hh hh').trans (upp _ _ (le_max_left ..) (le_max_left ..))

/-- Radius in terms of a simultaneous arithmetic bound on the
multiplier and binary length of the isogeny determinant. -/
theorem Geometry.bounded (p : Geometry R) (hr : IsAlgebraic ℚ R) (hr' : R ≠ 0)
    (hg : IsAlgebraic ℚ (Complex.exp (turn*p.γ 0))) (ha : ¬∀ᶠ r in edge, p.ratio r = R) :
    ∃ (L C : ℝ) (e : ℕ), 1 ≤ L ∧ 1 ≤ C ∧
      ∀ᶠ r in edge, ∀ (N : ℕ) (A : MatZ) (k : ℕ) (u : ℂ), 0 < N → A.det = N →
        frac A (p.z r) = p.w r → u * row A (p.z r) 1 ^ 12 = (N:ℂ)^12 * p.ratio r →
        Bounded u k k → L*N ≤ (2:ℝ)^k → Real.log ‖r⁻¹‖ ≤ C*((k:ℝ)+1)^e := by
  obtain ⟨L,hL,h⟩ := p.radius hr hg ha
  obtain ⟨H,hH⟩ := bounded_multiplier hr hr'
  obtain ⟨C,e,hC,h⟩ := h H (Nat.cast_nonneg _)
  refine ⟨L,C,2*e,hL,hC,?_⟩
  filter_upwards [h] with r h
  intro N A k u hN hA hw he hu hk
  have hn : (N:ℝ) ≤ 2^k := (le_mul_of_one_le_left (Nat.cast_nonneg _) hL).trans hk
  have hl : Real.log (N:ℝ) ≤ k := by
    have hh := Real.log_le_log (Nat.cast_pos.mpr hN) hn
    rw [Real.log_pow] at hh
    exact hh.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) (by
      linarith only [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]))
  have hk' : 0 ≤ (k:ℝ) := Nat.cast_nonneg _
  rw [pow_mul]
  refine h N A _ u hN hA hw he (by nlinarith only [hk']) (by nlinarith only [hk',hl]) ?_
  intro c l hc hl
  refine ⟨H*k^2,?_,hH k u hu hN (by exact_mod_cast hn) c l (by exact_mod_cast hc.trans hk)
    (by exact_mod_cast hl.trans hk)⟩
  rw [Nat.cast_mul,Nat.cast_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hk' (le_add_of_nonneg_right zero_le_one) 2) (Nat.cast_nonneg _)

theorem slash_row {A : MatZ} {z : ℂ} (hA : 0 < A.det) (hz : 0 < z.im) :
    slash A z * row A z 1 ^ 12 = disc (frac A z) / disc z := by
  rw [slash,mul_comm (_^12) (disc _),←div_div,div_mul_cancel₀ _ (pow_ne_zero _ (row_ne hA hz))]

theorem Chart.radius (p : Chart X Y R) (hal : IsAlgebraic ℚ R)
    (ha : ¬∀ᶠ r in edge, disc (p.w r) / disc (p.z r) = R) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ H : ℝ, 0 ≤ H → ∃ (C : ℝ) (e : ℕ), 1 ≤ C ∧
      ∀ᶠ r in edge, ∀ (N : ℕ) (A : MatZ) (v : ℝ), 0 < N → A.det = N →
        frac A (p.z r) = p.w r → 1 ≤ v → Real.log N ≤ v →
        ParameterCost R ((N:ℂ)^12*slash A (p.z r)) N L (H*v) →
        Real.log ‖r⁻¹‖ ≤ C*v^e := by
  have he : ¬ ∀ᶠ r in edge, p.toGeometry.ratio r = R := fun h =>
    ha ((p.disc_value.and h).mono fun _ h' => h'.1.trans h'.2)
  obtain ⟨L,hL,h⟩ := p.toGeometry.radius hal (p.turnγ.symm ▸ hal) he
  refine ⟨L,hL,fun H hH => ?_⟩
  obtain ⟨C,e,hC,h⟩ := h H hH
  refine ⟨C,e,hC,?_⟩
  filter_upwards [h,p.disc_value,p.high_z.eventually (eventually_gt_atTop 0)] with r h h' hz
  intro N A v hN hA hw hv hn hc
  refine h N A v _ hN hA hw ?_ hv hn hc
  change _ * row A (p.z r) 1 ^ 12 = _ * (p.θ r^12 * R)
  rw [mul_assoc,slash_row (hA.symm ▸ Int.natCast_pos.mpr hN) hz,hw,h']

/-- One may use any representatives of the two period classes. The
number field need only contain the multiplier. -/
theorem Chart.archimedean (p : Chart X Y R) (hal : IsAlgebraic ℚ R)
    (ha : ¬∀ᶠ r in edge, disc (p.w r) / disc (p.z r) = R) (M : ℝ) {B : ℕ} (hb : 0 < B) :
    ∃ (C : ℝ) (e : ℕ), 1 ≤ C ∧ ∀ᶠ r in edge,
      ∀ (N : ℕ) (A : MatZ) (z : ℂ), 0 < N → A.det = N → 0 < z.im →
        Delta.J z = X r → Delta.J (frac A z) = Y r →
      ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (u : K),
        (u:ℂ) = (N:ℂ)^12*slash A z → IsIntegral ℤ ((B:K)*u) →
        (∀ σ : K →+* ℂ, ‖σ u‖ ≤ M*(N:ℝ)^12) →
        Real.log ‖r⁻¹‖ ≤ C*((Module.finrank ℚ K : ℝ)*(1+Real.log N))^e := by
  have hr : R ≠ 0 := p.turnγ ▸ Complex.exp_ne_zero _
  obtain ⟨L,_,h⟩ := p.radius hal ha
  obtain ⟨H,hH,hc⟩ := hecke_parameter_bound hal hr (max L M) hb
  obtain ⟨C,e,hC,h⟩ := h H hH
  refine ⟨C,e,hC,?_⟩
  filter_upwards [h,p.J_value,p.high_z.eventually (eventually_gt_atTop 0),
    p.high_w.eventually (eventually_gt_atTop 0)] with r h hj hz hw
  intro N A z hn hA hz' hx hy K _ u hu hi hσ
  obtain ⟨D,hD,hd,hs⟩ := exists_map_slash_of_frac (σ:=RingEquiv.refl ℂ)
    (show 0 < A.det by rw [hA];exact_mod_cast hn) hz' hz (hx.trans hj.1.symm) hw (hy.trans hj.2.symm)
  have hl := Real.log_nonneg (show (1:ℝ) ≤ N by exact_mod_cast hn)
  have hv : 1+Real.log (N:ℝ) ≤ (Module.finrank ℚ K : ℝ)*(1+Real.log N) :=
    le_mul_of_one_le_left (by linarith) (Nat.one_le_cast.mpr Module.finrank_pos)
  refine h N D _ hn (hD.trans hA) hd ((le_add_of_nonneg_right hl).trans hv)
    ((le_add_of_nonneg_left zero_le_one).trans hv) ?_
  change slash A z = slash D (p.z r) at hs
  rw [←hs,←hu]
  intro c l hj hk
  have hm := mul_le_mul_of_nonneg_right (le_max_left L M) (Nat.cast_nonneg (α:=ℝ) N)
  obtain ⟨k,hk,h'⟩ := hc N hn K u hi
    (fun σ => (hσ σ).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)))
    c l (hj.trans hm) (hk.trans hm)
  exact ⟨k,by rwa [←mul_assoc],h'⟩

end
end ZilberPink.Legendre.CM.Node.Pole

/-!
# Ordinary Hecke matches at a common pole

An ordinary pair determines the multiplier over its own field.
Consequently the estimate uses the degree of any number field
containing the pair. No arithmetic assumption on the parameter
or the two period representatives is needed.
-/

namespace ZilberPink.Legendre.CM.Node.Pole

open Filter Set
open scoped Topology
noncomputable section

variable {X Y : ℂ → ℂ} {R : ℂ}

theorem Chart.ordinary (p : Chart X Y R) (hal : IsAlgebraic ℚ R)
    (ha : ¬∀ᶠ r in edge, disc (p.w r) / disc (p.z r) = R) (M : ℝ) {B : ℕ} (hb : 0 < B) :
    ∃ (C : ℝ) (e : ℕ), 1 ≤ C ∧ ∀ᶠ r in edge,
      ∀ (N : ℕ), 0 < N → Correspondence N (X r+768) (Y r+768) → X r+768 ∉ Andre.singular →
      ∀ (K : IntermediateField ℚ ℂ) [NumberField K], X r ∈ K → Y r ∈ K →
        (∀ (A : MatZ) (z : ℂ), A.det = N → 0 < z.im →
          X r = Delta.J z → Y r = Delta.J (frac A z) →
          let u := (N:ℂ)^12*slash A z
          IsIntegral ℤ ((B:ℂ)*u) ∧ ∀ σ : ℂ ≃+* ℂ, ‖σ u‖ ≤ M*(N:ℝ)^12) →
        Real.log ‖r⁻¹‖ ≤ C*((Module.finrank ℚ K : ℝ)*(1+Real.log N))^e := by
  obtain ⟨C,e,hC,h⟩ := p.archimedean hal ha M hb
  refine ⟨C,e,hC,?_⟩
  filter_upwards [h,p.J_value,p.high_z.eventually (eventually_gt_atTop 0),
    p.high_w.eventually (eventually_gt_atTop 0)] with r h hj hz hw
  intro N hn hm ho K _ hx hy hL
  rw [←hj.1,←hj.2] at hm
  rw [←hj.1] at hx ho
  obtain ⟨A,hA,hw'⟩ := (correspondence_iff_frac hn hz hw).mp hm
  have he := (congrArg Delta.J hw').trans hj.2
  have hp : 0 < A.det := hA.symm ▸ Int.natCast_pos.mpr hn
  have hs := slash_mem_field K hp hz (fun h => ho ⟨p.z r,⟨hz,h⟩,rfl⟩) hx (he.symm ▸ hy)
  let u := (N:K)^12*(⟨slash A (p.z r),hs⟩ : K)
  obtain ⟨hi,hσ⟩ := hL A _ hA hz hj.1.symm he.symm
  refine h N A _ hn hA hz hj.1 he K u rfl (isIntegral_algebraMap_iff (algebraMap K ℂ).injective |>.mp hi) ?_
  intro τ
  obtain ⟨σ,he⟩ := FrameConjugate.exists_extension K τ
  rw [←he]
  exact hσ σ

end
end ZilberPink.Legendre.CM.Node.Pole
