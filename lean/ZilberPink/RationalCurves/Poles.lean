import ZilberPink.RationalCurves.Markings
import ZilberPink.HeckeRatio.Distance

/-!
# Laurent units of a pair of rational invariants

At a pole the parameter and the leading coefficients are algebraic.
At two poles the denominator ratio absorbs the relative order of
the discriminants. A countability criterion excludes constant weight
times discriminant ratio.
-/

namespace ZilberPink.Legendre.CM.Node.HeckeTarget.RationalChart

open Filter Set Polynomial Pole
open scoped Topology
noncomputable section

variable {f : RationalChart} {s : ℂ} {P R : Polynomial Coeff}

theorem alg_of_root (hR : R ≠ 0) (hs : aeval s R = 0) : IsAlgebraic ℚ s := by
  have h : IsAlgebraic Coeff s := ⟨R,hR,hs⟩
  have : Algebra.IsAlgebraic ℚ Coeff := ⟨fun t =>
    (isAlgebraic_algHom_iff (algebraicClosure ℚ ℂ).val Subtype.val_injective).mp
      (mem_algebraicClosure_iff.mp t.property)⟩
  exact h.restrictScalars ℚ

theorem alg_div {x y : ℂ} (hx : IsAlgebraic ℚ x) (hy : IsAlgebraic ℚ y) : IsAlgebraic ℚ (x/y) :=
  mem_algebraicClosure_iff.mp ((algebraicClosure ℚ ℂ).div_mem
    (mem_algebraicClosure_iff.mpr hx) (mem_algebraicClosure_iff.mpr hy))

theorem alg_value (hs : IsAlgebraic ℚ s) (P : Polynomial Coeff) : IsAlgebraic ℚ (aeval s P) := by
  let t : Coeff := ⟨s,mem_algebraicClosure_iff.mpr hs⟩
  have he : aeval s P = (P.eval t : Coeff) := by
    change aeval (algebraMap Coeff ℂ t) P = algebraMap Coeff ℂ (P.eval t)
    rw [aeval_def,eval₂_at_apply]
  rw [he];exact mem_algebraicClosure_iff.mp (P.eval t).property

theorem value_ne (h : IsCoprime P R) (hr : aeval s R = 0) : aeval s P ≠ 0 := by
  intro he
  obtain ⟨a,b,hab⟩ := h
  have hh := congrArg (aeval s) hab
  simp only [map_add,map_mul,map_one,he,hr,mul_zero,zero_add,zero_ne_one] at hh

theorem analytic_value (P : Polynomial Coeff) (s : ℂ) :
    AnalyticAt ℂ (fun r => aeval (s+r) P) 0 := by
  simpa only [aeval_def,eval₂_eq_eval_map,Algebra.algebraMap_self,Polynomial.map_id] using
    (show AnalyticAt ℂ (fun r : ℂ => s+r) 0 from analyticAt_const.add analyticAt_id).aeval_polynomial
      (P.map (algebraMap Coeff ℂ))

theorem pole_unit (h : IsCoprime P R) (hR : R ≠ 0) (hr : aeval s R = 0) :
    ∃ (n : ℕ) (a : ℂ) (U : ℂ → ℂ), HasPole (fun r => aeval (s+r) P / aeval (s+r) R) n a ∧
      IsAlgebraic ℚ a ∧ AnalyticAt ℂ U 0 ∧ U 0 ≠ 0 ∧ IsAlgebraic ℚ (U 0) ∧
      ∀ r : ℂ, aeval (s+r) R = r^n * U r := by
  have hs := alg_of_root hR hr
  let t : Coeff := ⟨s,mem_algebraicClosure_iff.mpr hs⟩
  obtain ⟨E,hE,hE'⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd R hR t
  let n := rootMultiplicity t R
  let U := fun r : ℂ => aeval (s+r) E
  have hu : U 0 ≠ 0 := by
    intro he
    apply hE'
    apply dvd_iff_isRoot.mpr
    apply Subtype.ext
    change algebraMap Coeff ℂ (E.eval t) = 0
    rw [←eval₂_at_apply,←aeval_def]
    simpa only [U,add_zero] using he
  have he (r : ℂ) : aeval (s+r) R = r^n * U r := by
    conv_lhs => rw [hE,map_mul,map_pow,map_sub,aeval_X,aeval_C]
    change (s+r-s)^n * U r = _
    rw [add_sub_cancel_left]
  have hn : 0 < n := by
    by_contra! h
    have hh := he 0
    rw [add_zero,hr,Nat.eq_zero_of_le_zero h,pow_zero,one_mul] at hh
    exact hu hh.symm
  have ha : IsAlgebraic ℚ (U 0) := by simpa [U] using alg_value hs E
  refine ⟨n,aeval s P / U 0,U,?_,alg_div (alg_value hs P) ha,analytic_value _ _,hu,ha,he⟩
  refine ⟨hn,div_ne_zero (value_ne h hr) hu,fun r => aeval (s+r) P / U r,
    (analytic_value _ _).div (analytic_value _ _) hu,by simp,?_⟩
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [he,mul_comm (r^n),←div_div,div_mul_cancel₀ _ (pow_ne_zero n (show r ≠ 0 from hr))]

/-- The leading term of the weight is algebraic. Its order is the
difference of the pole orders. -/
theorem common_units (h : f.Valid) (hr : aeval s f.R = 0) (ht : aeval s f.T = 0) :
    ∃ (n m : ℕ) (a b : ℂ) (W : ℂ → ℂ),
      HasPole (fun r => f.X (s+r)) n a ∧ HasPole (fun r => f.Y (s+r)) m b ∧
      IsAlgebraic ℚ a ∧ IsAlgebraic ℚ b ∧ IsAlgebraic ℚ (W 0) ∧
      AnalyticAt ℂ W 0 ∧ W 0 ≠ 0 ∧ ∀ᶠ r in edge, f.Good (s+r) ∧ f.weight (s+r)*r^m = r^n*W r := by
  obtain ⟨n,a,U,hx,ha,hu,hu₀,hu',he⟩ := pole_unit h.1 h.2.2.1 hr
  obtain ⟨m,b,V,hy,hb,hv,hv₀,hv',he'⟩ := pole_unit h.2.1 h.2.2.2.1 ht
  refine ⟨n,m,a,b,fun r => U r / V r,hx,hy,ha,hb,alg_div hu' hv',hu.div hv hv₀,div_ne_zero hu₀ hv₀,?_⟩
  filter_upwards [self_mem_nhdsWithin,(hu.continuousAt.eventually_ne hu₀).filter_mono nhdsWithin_le_nhds,
    (hv.continuousAt.eventually_ne hv₀).filter_mono nhdsWithin_le_nhds] with r hr hu hv
  have hr : r ≠ 0 := hr
  rw [Good,weight,he,he']
  refine ⟨⟨mul_ne_zero (pow_ne_zero _ hr) hu,mul_ne_zero (pow_ne_zero _ hr) hv⟩,?_⟩
  rw [mul_comm (r^m),←div_div,div_mul_cancel₀ _ (pow_ne_zero m hr),mul_div_assoc]

theorem ratio_varies (hv : f.Valid) (hf : f.Free) {z w : ℂ → ℂ}
    (h : ∀ᶠ r in edge, f.Good (s+r) ∧ 0 < (z r).im ∧ 0 < (w r).im ∧
      Delta.J (z r) = f.X (s+r) ∧ Delta.J (w r) = f.Y (s+r)) (c : ℂ) :
    ¬∀ᶠ r in edge, f.weight (s+r) * (disc (w r) / disc (z r)) = c := by
  intro he
  let S := {a : ℂ | f.Good a ∧ Continuation.Occurs (f.weight a*c⁻¹) (f.X a+768) (f.Y a+768)}
  have hn : (insert 0 ((fun r : ℂ => s+r) ⁻¹' S)).Countable :=
    ((countable hv hf c⁻¹).preimage (fun _ _ h => add_left_cancel h)).insert 0
  have hm : ∀ᶠ r in edge, s+r ∈ S := by
    filter_upwards [h,he] with r h he
    obtain ⟨hg,hz,hw,hx,hy⟩ := h
    have hc : c ≠ 0 := he ▸ mul_ne_zero (div_ne_zero hg.1 hg.2) (div_ne_zero (disc_ne hw) (disc_ne hz))
    refine ⟨hg,z r,w r,hz,hw,by rw [hx],by rw [hy],?_⟩
    rw [←mul_div_assoc,div_eq_iff (disc_ne hz)] at he
    rw [mul_right_comm,he,mul_right_comm,mul_inv_cancel₀ hc,one_mul]
  have hb : insert 0 ((fun r : ℂ => s+r) ⁻¹' S) ∈ 𝓝 (0:ℂ) := by
    filter_upwards [eventually_nhdsWithin_iff.mp hm] with r hr
    by_cases h : r = 0
    · exact Or.inl h
    exact Or.inr (hr h)
  obtain ⟨_,ha,hb⟩ := mem_closure_iff_nhds.mp (hn.dense_compl ℂ 0) _ hb
  exact hb ha

theorem common_germs (h : f.Valid) (hf : f.Free) (hr : f.R.eval 0 = 0) (ht : f.T.eval 0 = 0) :
    ∃ z w W : ℂ → ℂ, Tendsto (fun r => (z r).im) edge atTop ∧ Tendsto (fun r => (w r).im) edge atTop ∧
      AnalyticAt ℂ W 0 ∧ (∀ᶠ r in edge, f.Good r ∧ f.X r = Delta.J (z r) ∧ f.Y r = Delta.J (w r) ∧
        f.weight r * disc (w r) = W r * disc (z r)) ∧ ∀ c : ℂ, ¬∀ᶠ r in edge, W r = c := by
  have ev (P : Polynomial Coeff) (h : P.eval 0 = 0) : aeval (0:ℂ) P = 0 := by
    rw [←map_zero (algebraMap Coeff ℂ),aeval_def,eval₂_at_apply,h]
  obtain ⟨n,m,a,b,V,hx,hy,_,_,_,hV,_,he⟩ := common_units h (ev _ hr) (ev _ ht)
  obtain ⟨u⟩ := hx.lift
  obtain ⟨v⟩ := hy.lift
  let z := period n u.L
  let w := period m v.L
  let W := fun r => V r * v.D r / u.D r
  have hu : u.D 0 ≠ 0 := u.eD.trans_ne (inv_ne_zero hx.2.1)
  have hz := high hx.1 u.hL
  have hw := high hy.1 v.hL
  have hh : ∀ᶠ r in edge, f.Good (0+r) ∧ 0 < (z r).im ∧ 0 < (w r).im ∧
      Delta.J (z r) = f.X (0+r) ∧ Delta.J (w r) = f.Y (0+r) := by
    filter_upwards [he,hz.eventually (eventually_gt_atTop 0),hw.eventually (eventually_gt_atTop 0),u.J_value,v.J_value]
      with r he hz hw hj hj'
    exact ⟨he.1,hz,hw,hj,hj'⟩
  have he' : ∀ᶠ r in edge, f.weight (0+r) * disc (w r) = W r * disc (z r) := by
    filter_upwards [he,u.disc_value,v.disc_value,(u.hD.continuousAt.eventually_ne hu).filter_mono nhdsWithin_le_nhds]
      with r he hz hw hu
    unfold z w W
    rw [hz,hw,←mul_assoc,he.2,mul_left_comm (_ / _),div_mul_cancel₀ _ hu,mul_assoc]
  refine ⟨z,w,W,hz,hw,(hV.mul v.hD).div u.hD hu,?_,fun c hc => ratio_varies h hf hh c ?_⟩
  · simp only [zero_add] at hh he'
    exact (hh.and he').mono fun _ h => ⟨h.1.1,h.1.2.2.2.1.symm,h.1.2.2.2.2.symm,h.2⟩
  filter_upwards [hh,he',hc] with r hh he hc
  rw [←mul_div_assoc,he,mul_div_cancel_right₀ _ (disc_ne hh.2.1),hc]

end
end ZilberPink.Legendre.CM.Node.HeckeTarget.RationalChart

/-!
# Ordinary Hecke matches near two poles

The analytic weight may cancel the relative pole order. If the
weighted ratio of discriminants varies, the logarithmic depth is
bounded by a polynomial in the field degree and logarithmic determinant.
-/

namespace ZilberPink.Legendre.CM.Node.Pole

open Filter Set RatioLog
open scoped Topology
noncomputable section

variable {X Y W B : ℂ → ℂ} {n m : ℕ} {a b : ℂ}

theorem HasPole.weighted_ordinary (hx : HasPole X n a) (hy : HasPole Y m b)
    (hw : AnalyticAt ℂ W 0) (hw₀ : W 0 ≠ 0) (he : ∀ᶠ r in edge, B r * r^m = r^n * W r)
    (hg : IsAlgebraic ℚ (a^m/b^n)) (hr : IsAlgebraic ℚ (W 0*a/b))
    (u : Lift X n a) (v : Lift Y m b)
    (ha : ¬∀ᶠ r in edge, B r * (disc (period m v.L r) / disc (period n u.L r)) = W 0*a/b)
    {D : ℕ} (hD : 0 < D) (A : ℝ) :
    ∃ (C : ℝ) (e : ℕ), 1 ≤ C ∧ ∀ᶠ r in edge,
      ∀ (N : ℕ), 0 < N → Correspondence N (X r+768) (Y r+768) → X r+768 ∉ Andre.singular →
        ∀ (K : IntermediateField ℚ ℂ) [NumberField K], X r ∈ K → Y r ∈ K → B r ∈ K →
          HeckeTarget.Weights D A (X r) (Y r) (B r) →
          Real.log ‖r⁻¹‖ ≤ C*((Module.finrank ℚ K:ℝ)*(1+Real.log N))^e := by
  obtain ⟨p,hz,hw',hg',hr'⟩ := hx.weighted_geometry hy hw hw₀ he u v
  have hn : (n:ℂ)^12 ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hx.1.ne')
  have hR := div_ne_zero (div_ne_zero (mul_ne_zero hw₀ hx.2.1) hy.2.1) hn
  have hal : IsAlgebraic ℚ (W 0*a/b/(n:ℂ)^12) :=
    mem_algebraicClosure_iff.mp ((algebraicClosure ℚ ℂ).div_mem (mem_algebraicClosure_iff.mpr hr)
      ((algebraicClosure ℚ ℂ).pow_mem ((algebraicClosure ℚ ℂ).natCast_mem n) 12))
  have hv : ¬∀ᶠ r in edge, p.ratio r = W 0*a/b/(n:ℂ)^12 := by
    intro h
    apply ha
    filter_upwards [h,hr'] with r h hr'
    rw [←hr',h,mul_div_cancel₀ _ hn]
  obtain ⟨L,C,e,hL,hC,h⟩ := p.bounded hal hR (hg'.symm ▸ hg) hv
  obtain ⟨M,hM,hb⟩ := HeckeTarget.weighted_parameter hD A (L*n*m)
  refine ⟨C*(M+1)^e,e,one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ (by linarith)),?_⟩
  filter_upwards [h,u.J_value,v.J_value,hr',(high hx.1 u.hL).eventually (eventually_gt_atTop 0),
    (high hy.1 v.hL).eventually (eventually_gt_atTop 0)] with r h hu hv hr' hu' hv'
  intro N hN hm ho K _ hx' hy' hw₁ hw₂
  rw [←hu,←hv] at hm
  obtain ⟨F,hF,hfrac⟩ := (correspondence_iff_frac hN hu' hv').mp hm
  rw [←hfrac] at hv hr'
  rw [←hu] at hx' ho hw₂
  rw [←hv] at hy' hw₂
  obtain ⟨k,hk,hU,hk'⟩ := hb K hN hF hu' ho hx' hy' hw₁ hw₂
  have hF' : (rescale F m n).det = (n*m*N:ℕ) := by rw [rescale_det,hF];push_cast;rfl
  have he' : frac (rescale F m n) (p.z r) = p.w r := by
    rw [hz,hw',rescale_frac _ hy.1,hfrac]
  have he'' : ((N:ℂ)^12*slash F (period n u.L r)*B r)*row (rescale F m n) (p.z r) 1^12 =
      ((n*m*N:ℕ):ℂ)^12 * p.ratio r := by
    rw [hz,rescale_row]
    rw [←slash_row (hF.symm ▸ Int.natCast_pos.mpr hN) hu'] at hr'
    push_cast
    linear_combination -((m:ℂ)*N)^12*hr'
  have hu := h _ _ k _ (Nat.mul_pos (Nat.mul_pos hx.1 hy.1) hN) hF' he' he'' hU
    (by simpa only [Nat.cast_mul,mul_assoc] using hk')
  have hh : 1 ≤ (Module.finrank ℚ K:ℝ)*(1+Real.log N) :=
    one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr Module.finrank_pos)
      (le_add_of_nonneg_right (Real.log_nonneg (Nat.one_le_cast.mpr hN)))
  have hk'' : (k:ℝ)+1 ≤ (M+1)*((Module.finrank ℚ K:ℝ)*(1+Real.log N)) := by linarith only [hk,hh]
  exact hu.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hk'' _) (by positivity)).trans_eq
    (by rw [mul_pow,mul_assoc]))

end
end ZilberPink.Legendre.CM.Node.Pole
