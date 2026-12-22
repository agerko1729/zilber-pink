import ZilberPink.RatioLogCusp
import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# Approximation of a fixed logarithm with varying degree

The degree as well as the logarithmic denominator and conjugate
bound may vary. The exponent of the separation bound is
polynomial in their common upper bound.
-/

namespace ZilberPink.RatioLog

open Filter
noncomputable section

theorem Bounded.pos {x : ℂ} {d m : ℕ} (h : Bounded x d m) : 0 < d := by
  obtain ⟨K,hK,x,_,hd,_⟩ := h
  letI := hK
  exact Module.finrank_pos.trans_le hd

def LogMeasure (γ : ℂ) :=
  ∃ C e : ℕ, ∀ k β, Bounded β k k → β ≠ γ → (b (C*k^e))⁻¹ ≤ ‖β-γ‖

private theorem rational_or_injective (γ : ℂ) :
    (∃ q : ℚ, (q:ℂ) = γ) ∨ Function.Injective (fun n : ℕ => Complex.exp (turn*γ)^n) := by
  by_cases h : Function.Injective (fun n : ℕ => Complex.exp (turn*γ)^n)
  · exact .inr h
  unfold Function.Injective at h
  push Not at h
  obtain ⟨i,j,he,hh⟩ := h
  change Complex.exp (turn*γ)^i = Complex.exp (turn*γ)^j at he
  rw [←Complex.exp_nat_mul,←Complex.exp_nat_mul] at he
  obtain ⟨n,hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp he
  have hv : ((i:ℂ)-j)*γ = n := by
    apply mul_right_cancel₀ turn_ne
    unfold turn at hn ⊢
    linear_combination hn
  refine .inl ⟨n/((i:ℚ)-j),?_⟩
  push_cast
  exact (div_eq_iff (sub_ne_zero.mpr (Nat.cast_injective.ne hh))).mpr (hv.symm.trans (mul_comm ..))

theorem rational_of_algebraic_turn {γ : ℂ} (h : IsAlgebraic ℚ (Complex.exp (turn*γ)))
    (ha : IsAlgebraic ℚ γ) : ∃ q : ℚ, (q:ℂ) = γ :=
  (rational_or_injective γ).resolve_right (fun hi => transcendental Complex.exp_two_pi_mul_I turn_norm h hi ha)

theorem algebraic_measure {γ : ℂ} (ha : IsAlgebraic ℚ γ) : LogMeasure γ := by
  obtain ⟨d,l,hl⟩ := exists_bounded ha
  refine ⟨(l+2)*(d+1),2,fun k β hk hn => ?_⟩
  have hk' := hk.pos
  obtain ⟨F,hF,x,y,hx,hy,hd,⟨C⟩⟩ := hl.join hk
  letI := hF
  let σ := algebraMap F ℂ
  let z := (C.a:F)*(C.b:F)*(y-x)
  have hz : Sized z (l+k+1) := by
    have hb : Sized (-(C.b:F)) k := by
      have hb' := Sized.nat (K:=F) C.b_le
      exact ⟨hb'.integral.neg,fun g => by rw [map_neg,norm_neg];exact hb'.bound g⟩
    have hh := ((Sized.nat C.a_le).mul C.second).add (C.first.mul hb)
    have he : z = (C.a:F)*(C.b*y)+(C.a*x)*(-(C.b:F)) := by unfold z;ring
    rwa [he]
  have he : ‖σ z‖ = (C.a:ℝ)*C.b*‖β-γ‖ := by
    unfold z
    rw [map_mul,map_mul,map_sub,map_natCast,map_natCast,norm_mul,norm_mul,Complex.norm_natCast,Complex.norm_natCast]
    change _ * ‖(y:ℂ)-(x:ℂ)‖ = _
    rw [hx,hy]
  have hn' : z ≠ 0 := by
    intro h
    have hpos : 0 < ‖σ z‖ := by
      rw [he]
      exact mul_pos (mul_pos (Nat.cast_pos.mpr C.apos) (Nat.cast_pos.mpr C.bpos))
        (norm_pos_iff.mpr (sub_ne_zero.mpr hn))
    simp [h] at hpos
  have hh : 1 ≤ b ((l+k+1)*Module.finrank ℚ F)*‖σ z‖ := le_of_not_gt (fun h => hn' (hz.eq_zero σ h))
  have ha' : (C.a:ℝ)*C.b ≤ b (l+k+1) := by
    apply le_trans _ (b_mono (Nat.le_succ (l+k)))
    rw [b_add]
    exact mul_le_mul (show (C.a:ℝ) ≤ b l by unfold b;exact_mod_cast C.a_le)
      (show (C.b:ℝ) ≤ b k by unfold b;exact_mod_cast C.b_le) (by positivity) (b_pos _).le
  have hd' : (l+k+1)*Module.finrank ℚ F+(l+k+1) ≤ (l+2)*(d+1)*k^2 := by
    rw [←Nat.mul_succ,show (l+2)*(d+1)*k^2 = ((l+2)*k)*((d+1)*k) by ring]
    apply Nat.mul_le_mul <;> nlinarith
  rw [he] at hh
  rw [←one_div,div_le_iff₀ (b_pos _),mul_comm]
  calc
    _ ≤ b ((l+k+1)*Module.finrank ℚ F)*((C.a:ℝ)*C.b*‖β-γ‖) := hh
    _ ≤ b ((l+k+1)*Module.finrank ℚ F+(l+k+1))*‖β-γ‖ := by
      rw [b_add,mul_assoc (b ((l+k+1)*Module.finrank ℚ F))]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ha' (norm_nonneg _)) (b_pos _).le
    _ ≤ _ := mul_le_mul_of_nonneg_right (b_mono hd') (norm_nonneg _)

theorem logarithm_measure {γ : ℂ} (h : IsAlgebraic ℚ (Complex.exp (turn*γ))) : LogMeasure γ := by
  rcases rational_or_injective γ with ⟨q,rfl⟩|hi
  · exact algebraic_measure (isAlgebraic_algebraMap q)
  obtain ⟨d,l,hα⟩ := exists_bounded h
  obtain ⟨t,ht⟩ := exists_nat_gt (16*‖turn‖*(1+‖γ‖)/Real.log 2)
  obtain ⟨S,hS⟩ := eventually_atTop.mp ((power_large 16 5).and (power_large (max ‖turn‖ ‖γ‖) 0))
  let T := d+l+t+1
  let R := 3*cost T+4+S
  refine ⟨R^12,24,fun k β hk _ => ?_⟩
  have hk' := hk.pos
  let D := T*k
  have hD : T ≤ D := Nat.le_mul_of_pos_right _ hk'
  have hd : d*k ≤ D := Nat.mul_le_mul_right k (by unfold T;omega)
  have hl : l ≤ D := (show l ≤ T by unfold T;omega).trans hD
  have hτ : t ≤ D := (show t ≤ T by unfold T;omega).trans hD
  let m := R*k^2
  have hm : R ≤ m := Nat.le_mul_of_pos_right _ (by positivity)
  have hM : 3*cost D+4 ≤ m := by
    have h₁ : 24+2*D ≤ (24+2*T)*k := by unfold D;nlinarith
    have h₂ : D+1 ≤ (T+1)*k := by unfold D;nlinarith
    have h₃ : cost D ≤ cost T*k^2 := by
      unfold cost
      rw [show (24+2*T)*(T+1)*k^2 = ((24+2*T)*k)*((T+1)*k) by ring]
      exact Nat.mul_le_mul h₁ h₂
    unfold m R
    nlinarith only [h₃,hk',Nat.zero_le (S*k^2)]
  have hk'' : k ≤ m := (Nat.le_self_pow (by decide) _).trans
    (Nat.le_mul_of_pos_left (k^2) (show 0 < R by unfold R;omega))
  obtain ⟨hb,hn⟩ := hS m ((show S ≤ R by unfold R;omega).trans hm)
  rw [pow_zero,mul_one] at hn
  obtain ⟨F,hF,x,y,hx,hy,he,⟨C⟩⟩ := (hα.mono le_rfl hl).join (hk.mono le_rfl hk'')
  letI := hF
  let σ := algebraMap F ℂ
  have hX : σ x = Complex.exp (turn*γ) := hx
  have hY : σ y = β := hy
  have hf : Frequencies turn γ (σ x) D m :=
    ⟨Complex.exp_two_pi_mul_I,turn_norm,(le_max_left ..).trans hn.le,(le_max_right ..).trans hn.le,hX.symm,
      (div_le_iff₀ (by positivity)).mp (ht.le.trans (Nat.cast_le.mpr hτ))⟩
  have hj : Function.Injective (fun s : ℕ => x^s) := by
    intro i j hh
    apply hi
    simpa only [map_pow,hX] using congrArg σ hh
  have hb' : 16*m^5 ≤ 2^m := by unfold b at hb;exact_mod_cast hb.le
  rw [←hY,show R^12*k^24 = m^12 by unfold m;ring]
  exact (quantitative C σ hf hj (he.trans hd) hM hb').le

theorem LogMeasure.exponential {γ : ℂ} (h : LogMeasure γ) :
    ∃ (C : ℝ) (e : ℕ), 1 ≤ C ∧ ∀ (k : ℕ) (β : ℂ), Bounded β k k → β ≠ γ →
      Real.exp (-C*(k:ℝ)^e) ≤ ‖β-γ‖ := by
  obtain ⟨c,e,h⟩ := h
  let C := max 1 ((c:ℝ)*Real.log 2)
  refine ⟨C,e,le_max_left ..,fun k β hk hn => le_trans ?_ (h k β hk hn)⟩
  have he : b (c*k^e) = Real.exp (((c:ℝ)*Real.log 2)*(k:ℝ)^e) := by
    rw [mul_right_comm,←Nat.cast_pow,←Nat.cast_mul,Real.exp_nat_mul,Real.exp_log (by norm_num)]
    rfl
  rw [he,←Real.exp_neg,Real.exp_le_exp,neg_mul,neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)

end
end ZilberPink.RatioLog

/-!
# Converting an approximation into a bound for the logarithmic radius
-/

namespace ZilberPink.RatioLog

noncomputable section

theorem Bounded.algebraic {x : ℂ} {d m : ℕ} (h : Bounded x d m) : IsAlgebraic ℚ x := by
  obtain ⟨K,hK,x,he,_,_⟩ := h
  letI := hK
  rw [←he]
  exact (IsIntegral.of_finite ℚ x).map K.val |>.isAlgebraic

theorem LogMeasure.cost {γ : ℂ} (h : LogMeasure γ) (M H : ℝ) (hM : 1 ≤ M) (hH : 0 ≤ H) :
    ∃ (C : ℝ) (e : ℕ), 1 ≤ C ∧ ∀ {r β : ℂ} {k N : ℕ} {v : ℝ},
      r ≠ 0 → 0 < N → 1 ≤ v → Real.log N ≤ v → (k:ℝ) ≤ H*v →
      Bounded β k k → ‖β-γ‖ ≤ M*N*‖r‖ → (β = γ → 1 ≤ M*N*‖r‖) →
      Real.log ‖r⁻¹‖ ≤ C*v^e := by
  obtain ⟨A,e,hA,h⟩ := h.exponential
  let C := A*H^e + Real.log M + 1
  have hC : 1 ≤ C := le_add_of_nonneg_left (add_nonneg (by positivity) (Real.log_nonneg hM))
  refine ⟨C,e+1,hC,fun {r β k N v} hr hn hv hl hk hb he hh => ?_⟩
  have he' : Real.exp (-A*(k:ℝ)^e) ≤ M*N*‖r‖ := by
    by_cases h' : β = γ
    · exact (Real.exp_le_one_iff.mpr (by rw [neg_mul,neg_nonpos];positivity)).trans (hh h')
    exact (h k β hb h').trans he
  have hg := Real.log_le_log (Real.exp_pos _) he'
  rw [Real.log_exp,Real.log_mul (by positivity) (norm_ne_zero_iff.mpr hr),
    Real.log_mul (by positivity) (by positivity)] at hg
  rw [norm_inv,Real.log_inv]
  calc
    _ ≤ A*(k:ℝ)^e + Real.log M + v := by linarith only [hg,hl]
    _ ≤ A*H^e * v^e + Real.log M + v := by
      rw [mul_assoc,←mul_pow]
      gcongr
    _ ≤ C*v^(e+1) := by
      unfold C
      rw [add_mul,add_mul,one_mul]
      exact add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hv (by omega)) (by positivity))
        (le_mul_of_one_le_right (Real.log_nonneg hM) (one_le_pow₀ hv)))
        (le_self_pow₀ hv (by omega))

end
end ZilberPink.RatioLog

/-!
# Analytic quotients and logarithmic growth

The quotient of two analytic germs is bounded near the origin
or grows at least like the reciprocal of the distance. Neither
is consistent with growth comparable to a divergent logarithm.
-/

namespace ZilberPink.Legendre.CM.Node.Pole

open Filter
open scoped Topology
noncomputable section

theorem exclude_log {f g : ℂ → ℂ} {h : ℂ → ℝ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (h₁ : Tendsto h (𝓝[≠] 0) atTop) (h₂ : Tendsto (fun r => ‖r‖*h r) (𝓝[≠] 0) (𝓝 0)) :
    ∀ᶠ r in 𝓝[≠] 0, g r ≠ 0 → ¬(h r*‖g r‖ ≤ ‖f r‖ ∧ ‖f r‖ ≤ 4*h r*‖g r‖) := by
  have hh := h₁.eventually (eventually_gt_atTop 0)
  by_cases h₀ : ∀ᶠ r in 𝓝 0, g r = 0
  · filter_upwards [h₀.filter_mono nhdsWithin_le_nhds] with r hr hn
    exact (hn hr).elim
  by_cases hf₀ : ∀ᶠ r in 𝓝 0, f r = 0
  · filter_upwards [hf₀.filter_mono nhdsWithin_le_nhds,hh] with r hr hp hn he
    rw [hr,norm_zero] at he
    exact (mul_pos hp (norm_pos_iff.mpr hn)).not_ge he.1
  obtain ⟨n,u,hu,hu₀,hu'⟩ := hf.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hf₀
  obtain ⟨m,v,hv,hv₀,hv'⟩ := hg.exists_eventuallyEq_pow_smul_nonzero_iff.mpr h₀
  have U : Tendsto (fun r => ‖u r‖) (𝓝[≠] 0) (𝓝 ‖u 0‖) := hu.continuousAt.norm.tendsto.mono_left nhdsWithin_le_nhds
  have V : Tendsto (fun r => ‖v r‖) (𝓝[≠] 0) (𝓝 ‖v 0‖) := hv.continuousAt.norm.tendsto.mono_left nhdsWithin_le_nhds
  have ht := (h₁.atTop_mul_pos (norm_pos_iff.mpr hv₀) V).eventually (eventually_gt_atTop (‖u 0‖+1))
  have hs := ((h₂.const_mul 4).mul V).eventually_lt U (by simp [hu₀])
  filter_upwards [hu'.filter_mono nhdsWithin_le_nhds,hv'.filter_mono nhdsWithin_le_nhds,hh,ht,hs,
    U.eventually (gt_mem_nhds (lt_add_one _)),self_mem_nhdsWithin,
    (show ∀ᶠ r : ℂ in 𝓝 0, r ∈ Metric.ball 0 1 from Metric.ball_mem_nhds _ zero_lt_one).filter_mono nhdsWithin_le_nhds]
    with r hu' hv' hp ht hs hb hn hr _ he
  simp only [sub_zero,smul_eq_mul] at hu' hv'
  simp only [hu',hv',norm_mul,norm_pow] at he
  have hr' : ‖r‖ ≤ 1 := (mem_ball_zero_iff.mp hr).le
  have hp' : 0 < ‖r‖ := norm_pos_iff.mpr hn
  by_cases hmn : m ≤ n
  · have he' : ‖r‖^m*(h r*‖v r‖) ≤ ‖r‖^m*‖u r‖ := by
      rw [mul_left_comm]
      exact he.1.trans (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hp'.le hr' hmn) (norm_nonneg _))
    exact (hb.trans ht).not_ge (le_of_mul_le_mul_left he' (pow_pos hp' _))
  have he' : ‖r‖^n*‖u r‖ ≤ ‖r‖^n*(4*(‖r‖*h r)*‖v r‖) := calc
    _ ≤ 4*h r*(‖r‖^m*‖v r‖) := he.2
    _ ≤ 4*h r*(‖r‖^(n+1)*‖v r‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hp'.le hr' (by omega))
        (norm_nonneg _)) (by positivity)
    _ = _ := by rw [pow_succ];ring
  exact hs.not_ge (le_of_mul_le_mul_left he' (pow_pos hp' _))

end
end ZilberPink.Legendre.CM.Node.Pole
