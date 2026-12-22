import ZilberPink.RationalCurves.Weights
import ZilberPink.HeckeRatio.Valuations
import ZilberPink.FiniteDiscriminant.Separation

/-!
# Comparing a Hecke discriminant with a fixed nonintegral limit

The shifted invariant t lies outside the valuation ring.
One can divide by the divisor of the Hecke determinant by
requesting extra terms of the Laurent expansion.
-/

namespace ZilberPink.Legendre.CM.DiscPart
noncomputable section
variable (V : ValuationSubring ℂ) {x y t s : ℂ}

private theorem mul_close {a b c d : ℂ} (hc : c ∈ V) (hb : b ∈ V)
    (h₁ : s*(a-c) ∈ V) (h₂ : s*(b-d) ∈ V) : s*(a*b-c*d) ∈ V := by
  rw [show s*(a*b-c*d)=s*(a-c)*b+c*(s*(b-d)) by ring]
  exact V.toSubring.add_mem (V.toSubring.mul_mem h₁ hb) (V.toSubring.mul_mem hc h₂)

private theorem pow_close (hx : x ∈ V) (hy : y ∈ V) (h : s*(x-y) ∈ V) (k : ℕ) :
    s*(x^k-y^k) ∈ V := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,pow_succ]
    exact mul_close V (V.toSubring.pow_mem hy k) hx ih h

private theorem inv_close (hx : x ≠ 0) (hy : y ≠ 0) (hi : x⁻¹ ∈ V) (hj : y⁻¹ ∈ V)
    (h : s*(x-y) ∈ V) : s*(x⁻¹-y⁻¹) ∈ V := by
  rw [show s*(x⁻¹-y⁻¹)=-(s*(x-y))*(x⁻¹*y⁻¹) by field_simp;ring]
  exact V.toSubring.mul_mem (V.toSubring.neg_mem h) (V.toSubring.mul_mem hi hj)

theorem part_lipschitz (hx : x ∉ V) (hy : y ∉ V) (h : s*(x-y) ∈ V) (k : ℕ) :
    s*(part k x-part k y) ∈ V := by
  have hi := (V.mem_or_inv_mem _).resolve_left hx
  have hj := (V.mem_or_inv_mem _).resolve_left hy
  have hh := inv_close V (pole_ne V hx) (pole_ne V hy) hi hj h
  induction k with
  | zero => simp [part,poly]
  | succ k ih =>
    rw [part_succ _ (pole_ne V hx),part_succ _ (pole_ne V hy)]
    have he := V.toSubring.mul_mem (integral_mem V (advance_mem k)) (pow_close V hi hj hh (k+1))
    rw [inv_pow,inv_pow] at he
    convert V.toSubring.add_mem ih he using 1;ring

theorem approximate_div {N : ℕ} {A : MatZ} {z : ℂ} (hn : 0 < N) (ha : A.det = N) (hz : 0 < z.im)
    (hx : Delta.J z ∉ V) (hy : Delta.J (frac A z) ∉ V)
    (ht : t ∉ V) (h₀ : IsAlgebraic ℚ t) (h₁ : t/Delta.J z ∈ V) (h₂ : t/Delta.J (frac A z) ∈ V) (k : ℕ) :
    let x := Delta.J z
    let y := Delta.J (frac A z)
    ∃ e ∈ N.divisors, t^k*(multiplier N A z*y/x/(e:ℂ)^12-part k y/part k x) ∈ V := by
  intro x y
  obtain ⟨D,_,hD⟩ := RatioLog.clear_local h₀
  let m := D*(N^12)
  obtain ⟨e,he,h⟩ := approximate hn V (k+m) ha hz hx hy
  have hp := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors he) hn
  have hd := Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors he)
  have hv := hD V ht (pow_pos hp 12) ((Nat.pow_le_pow_left hd 12).trans (Nat.lt_two_pow_self (n:=N^12)).le)
  rw [Nat.cast_pow] at hv
  let u := multiplier N A z*y/x
  let w := fun n => part n y/part n x
  have h₃ : t^(k+1)*(u/(e:ℂ)^12-w (k+m)) ∈ V := by
    have hr := V.toSubring.mul_mem (h t h₁ h₂) hv
    change t^(k+m+1)*(u-(e:ℂ)^12*w (k+m))*(t^m*(e:ℂ)^12)⁻¹ ∈ V at hr
    have he' : (e:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    rw [add_right_comm k m 1,pow_add] at hr
    convert hr using 1; field_simp [pole_ne V ht]
  have h₄ := ratio_close V (Nat.le_add_right k m) hx hy h₁ h₂
  have h₅ := V.toSubring.mul_mem (V.toSubring.add_mem h₃ h₄) ((V.mem_or_inv_mem _).resolve_left ht)
  refine ⟨e,he,?_⟩
  change t^k*(u/(e:ℂ)^12-w k) ∈ V
  change (t^(k+1)*(u/(e:ℂ)^12-w (k+m))+t^(k+1)*(w (k+m)-w k))*t⁻¹ ∈ V at h₅
  rwa [←mul_add,sub_add_sub_cancel,pow_succ,mul_right_comm (t^k),mul_assoc,mul_inv_cancel₀ (pole_ne V ht),mul_one] at h₅

theorem normalized_close {N : ℕ} {A : MatZ} {z w : ℂ} (hn : 0 < N) (ha : A.det = N)
    (hz : 0 < z.im) (k : ℕ) (ht : t ∉ V) (ht' : IsAlgebraic ℚ t) (hw : w ∈ V)
    (hx : Delta.J z ∉ V) (hy : Delta.J (frac A z) ∉ V)
    (h₁ : t/Delta.J z ∈ V) (h₂ : t/Delta.J (frac A z) ∈ V)
    (h₃ : t^k/Delta.J z ∈ V) (h₄ : t^k*(Delta.J (frac A z)-t) ∈ V) (h₅ : t^k*(w-1) ∈ V) :
    ∃ e ∈ N.divisors, t^k*(multiplier N A z*(w/Delta.J z)/(e:ℂ)^12-part k t/t) ∈ V := by
  let x := Delta.J z
  let y := Delta.J (frac A z)
  obtain ⟨e,he,he'⟩ := approximate_div V hn ha hz hx hy ht ht' h₁ h₂ k
  have hxp := part_unit V k hx
  have htp := part_unit V k ht
  have hxi : t^k*(part k x-1) ∈ V := by
    have hu := part_scale V (Nat.zero_le k) hx h₃
    rw [show part 0 x = 1 by simp [part,poly]] at hu
    simpa only [zero_add,pow_one] using hu
  have hxi' := inv_close V hxp.2.1 one_ne_zero hxp.2.2 (by simp) hxi
  have hp := mul_close V htp.1 hxp.2.2 (part_lipschitz V hy ht h₄ k) hxi'
  let α := multiplier N A z*y/x/(e:ℂ)^12
  have hv : t^k*(α-part k t) ∈ V := by
    simp only [inv_one,mul_one,←div_eq_mul_inv] at hp
    simpa only [←mul_add,sub_add_sub_cancel] using V.toSubring.add_mem he' hp
  have hu := mul_close V htp.1 hw hv h₅
  rw [mul_one] at hu
  have hy' := (V.mem_or_inv_mem y).resolve_left hy
  have hh := inv_close V (pole_ne V hy) (pole_ne V ht) hy' ((V.mem_or_inv_mem t).resolve_left ht) h₄
  have hf := mul_close V htp.1 hy' hu hh
  have hy₀ : y ≠ 0 := pole_ne V hy
  have hm : α*w*y⁻¹ = multiplier N A z*(w/x)/(e:ℂ)^12 := by
    unfold α
    rw [show ∀ b : ℂ, b*y/x/(e:ℂ)^12*w*y⁻¹ = b*(w/x)/(e:ℂ)^12*(y*y⁻¹) by intro b;ring,
      mul_inv_cancel₀ hy₀,mul_one]
  rw [hm] at hf
  exact ⟨e,he,hf⟩

end
end ZilberPink.Legendre.CM.DiscPart

/-!
# A rational function near a finite pole of its partner

The limiting value t is in shifted j-coordinates. If D^(k+2)
fails to clear the inverse parameter, each rational function
regular at zero agrees with its limit to precision t^k.
-/

namespace ZilberPink.Legendre.CM.Node.HeckeTarget.RationalChart
open Polynomial ModularValuation DiscPart
noncomputable section

private theorem enlarge {V : ValuationSubring ℂ} {a b : ℕ} {u : ℂ}
    (h : a ∣ b) (hu : (a:ℂ)*u ∈ V) : (b:ℂ)*u ∈ V := by
  obtain ⟨c,rfl⟩ := h
  rw [Nat.cast_mul,mul_right_comm]
  exact V.toSubring.mul_mem hu (natCast_mem V.toSubring c)

private theorem decrease {V : ValuationSubring ℂ} {a : ℕ} {s : ℂ} {j k : ℕ}
    (h : (a:ℂ)^k/s ∉ V) (hj : j ≤ k) : (a:ℂ)^j/s ∉ V := by
  intro he
  apply h
  rw [←Nat.sub_add_cancel hj,pow_add,mul_div_assoc]
  exact V.toSubring.mul_mem (V.toSubring.pow_mem (natCast_mem V.toSubring a) _) he

private theorem regular_close (P Q : Polynomial Coeff) (hQ : Q.eval 0 ≠ 0) :
    ∃ a : ℕ, 0 < a ∧ ∀ {b k : ℕ}, a ∣ b → ∀ {V : ValuationSubring ℂ} {t s : ℂ},
      (b:ℂ)*t ∈ V → (b:ℂ)^(k+2)/s ∉ V →
      aeval s Q ≠ 0 ∧ t^k*(aeval s P/aeval s Q - ((P.eval 0/Q.eval 0 : Coeff):ℂ)) ∈ V.nonunits := by
  let c := P.eval 0 / Q.eval 0
  obtain ⟨H,hH⟩ : Polynomial.X ∣ P-C c*Q := X_dvd_iff.mpr (by
    rw [coeff_zero_eq_eval_zero]
    simp [c,hQ])
  obtain ⟨a,ha,h₁⟩ := unit_bound Q hQ
  obtain ⟨e,he,h₂⟩ := disk_integral H
  refine ⟨a*e,mul_pos ha he,fun {b k} hb {V t s} ht hs => ?_⟩
  let R := V.toSubring
  have hbp : (b:ℂ)*s⁻¹ ∉ V := by simpa only [pow_one,div_eq_mul_inv] using decrease hs (show 1 ≤ k+2 by omega)
  have hb' := (mul_ne_zero_iff.mp (pole_ne V hbp)).1
  have hi : s⁻¹ ∉ V := fun h => hbp (R.mul_mem (natCast_mem R b) h)
  have hv : s ∈ V := by simpa only [inv_inv] using V.nonunits_subset (inv_small V hi)
  have hq := h₁ ((dvd_mul_right a e).trans hb) hbp
  rw [inv_inv] at hq
  have hu := enlarge ((dvd_mul_left e a).trans hb)
    (h₂ R (fun _ h => integral_mem V h) s hv)
  have hm := mul_nonunit V (R.mul_mem (R.mul_mem (R.pow_mem ht k) hu) hq.inverse) (inv_small V hs)
  have hz := congrArg (aeval s) hH
  rw [map_sub,map_mul,aeval_C,map_mul,aeval_X] at hz
  change aeval s P - (c:ℂ)*aeval s Q = s*aeval s H at hz
  have hx : aeval s P / aeval s Q - (c:ℂ) = s*aeval s H/aeval s Q := by
    rw [←hz,sub_div,mul_div_cancel_right₀ _ hq.ne]
  refine ⟨hq.ne,?_⟩
  rw [hx]
  rw [inv_div,mul_pow,pow_add] at hm
  convert hm using 1
  field_simp

/-- The normalized discriminant of a Hecke match at a single pole
approximates the Laurent expansion at the other invariant's limit. -/
theorem pole_approx (f : RationalChart) (hv : f.Valid) (hx : f.R.eval 0 = 0) (hy : f.T.eval 0 ≠ 0) :
    let c := f.T.eval 0 / f.P.eval 0
    let t : ℂ := ((f.Q.eval 0 / f.T.eval 0 : Coeff) : ℂ)
    ∃ b : ℕ, 0 < b ∧ ∀ (V : ValuationSubring ℂ) {s : ℂ} {N k : ℕ} {M : MatZ} {z : ℂ},
      0 < k → f.Good s → 0 < N → M.det = N → 0 < z.im →
      f.X s = Delta.J z → f.Y s = Delta.J (frac M z) → (b:ℂ)^(k+2)/s ∉ V →
      t ∉ V ∧ ∃ e ∈ N.divisors,
        t^k*(multiplier N M z*((c:ℂ)*f.weight s)/(e:ℂ)^12-part k t/t) ∈ V := by
  intro c t
  have hp : f.P.eval 0 ≠ 0 := by
    intro h
    obtain ⟨U,W,he⟩ := hv.1
    have hh := congrArg (eval (0:Coeff)) he
    simp [h,hx] at hh
  let G := C c*f.P
  have hG : G.eval 0 / f.T.eval 0 = 1 := by simp [G,c,hp,hy]
  obtain ⟨a,ha,h₁⟩ := regular_close f.R f.P hp
  obtain ⟨d,hd,h₂⟩ := regular_close f.Q f.T hy
  obtain ⟨e,he,h₃⟩ := regular_close G f.T hy
  obtain ⟨m,hm,h₄⟩ := denominator (f.Q.eval 0 / f.T.eval 0)
  let b := (a*d)*(e*m)
  refine ⟨b,by unfold b;positivity,?_⟩
  intro V s N k M z hk hs hN hM hz hi hj hdeep
  let S := V.toSubring
  have ht : (b:ℂ)*t ∈ V := enlarge ((dvd_mul_left m e).trans (dvd_mul_left _ _)) (integral_mem V h₄)
  have deep (j : ℕ) (hh : j ≤ k) : (b:ℂ)^(j+2)/s ∉ V := decrease hdeep (by omega)
  let x := Delta.J z
  let y := Delta.J (frac M z)
  let w := aeval s G / aeval s f.T
  have hX (j : ℕ) (hh : j ≤ k) : aeval s f.P ≠ 0 ∧ t^j/x ∈ V.nonunits := by
    have hu := h₁ ((dvd_mul_right a d).trans (dvd_mul_right _ _)) ht (deep j hh)
    rw [hx,zero_div] at hu
    change aeval s f.P ≠ 0 ∧ t^j*(aeval s f.R / aeval s f.P-0) ∈ V.nonunits at hu
    rw [show x = aeval s f.P / aeval s f.R from hi.symm,div_eq_mul_inv,inv_div]
    simpa only [sub_zero] using hu
  have hY (j : ℕ) (hh : j ≤ k) : t^j*(y-t) ∈ V := by
    rw [show y = aeval s f.Q / aeval s f.T from hj.symm]
    exact V.nonunits_subset (h₂ ((dvd_mul_left d a).trans (dvd_mul_right _ _)) ht (deep j hh)).2
  have hW (j : ℕ) (hh : j ≤ k) : t^j*(w-1) ∈ V := by
    have hu := (h₃ ((dvd_mul_right e m).trans (dvd_mul_left _ _)) ht (deep j hh)).2
    rw [hG] at hu
    exact V.nonunits_subset hu
  have hp' := (hX 0 (Nat.zero_le _)).1
  have hx' : x ∉ V := by
    have hu := (hX 0 (Nat.zero_le _)).2
    rw [pow_zero,one_div,V.inv_mem_nonunits_iff] at hu
    exact hu.resolve_left (show Delta.J z ≠ 0 by rw [←hi];exact div_ne_zero hp' hs.1)
  have hy' : y ∉ V := by
    intro hh
    have : IsIntegrallyClosedIn S ℂ := inferInstanceAs (IsIntegrallyClosedIn V ℂ)
    have hc : Correspondence N (x+768) (y+768) := ⟨z,hz,rfl,M,hM,rfl⟩
    have ht := (correspondence_iff S hN hc).mpr (S.add_mem hh (natCast_mem S 768))
    exact hx' (by simpa using S.sub_mem ht (natCast_mem S 768))
  have hy₀ : y-t ∈ V := by simpa only [pow_zero,one_mul] using hY 0 (Nat.zero_le _)
  have ht' : t ∉ V := fun h => hy' (by simpa using S.add_mem hy₀ h)
  have hw : w ∈ V := by simpa using S.add_mem (hW 0 (Nat.zero_le _)) S.one_mem
  have hi' : t/x ∈ V := by simpa using V.nonunits_subset (hX 1 hk).2
  have hj' : t/y ∈ V := by
    rw [show t/y=1-(y-t)*y⁻¹ by field_simp [pole_ne V hy'];ring]
    exact S.sub_mem S.one_mem (S.mul_mem hy₀ ((V.mem_or_inv_mem _).resolve_left hy'))
  have halg : IsAlgebraic ℚ t := mem_algebraicClosure_iff.mp (f.Q.eval 0/f.T.eval 0).property
  have hh := normalized_close V hN hM hz k ht' halg hw hx' hy' hi' hj'
    (V.nonunits_subset (hX k le_rfl).2) (hY k le_rfl) (hW k le_rfl)
  refine ⟨ht',?_⟩
  have hv' : w/Delta.J z = (c:ℂ)*f.weight s := by
    rw [←hi,X,weight]
    unfold w G
    rw [map_mul,aeval_C]
    change ((c:ℂ)*aeval s f.P / aeval s f.T) / (aeval s f.P / aeval s f.R) = _
    field_simp [hs.1,hs.2]
  rwa [hv'] at hh

end
end ZilberPink.Legendre.CM.Node.HeckeTarget.RationalChart

/-!
# A denominator bound at a single pole

At a Hecke match the rescaled multiplier has bounded arithmetic
complexity. At places where the inverse parameter is very large
it approximates the Laurent discriminant at the target limit.
Finite-place separation excludes this uniformly.
-/

namespace ZilberPink.Legendre.CM.Node.HeckeTarget.RationalChart
open RatioLog DiscPart
noncomputable section

private theorem div_nat {β : ℂ} {m r : ℕ} (h : Bounded β m m) {d : ℕ} (hd : 0 < d) (he : d ≤ 2^r) :
    Bounded (β/d) (m+r) (m+r) := by
  obtain ⟨K,hK,u,hu,hD,c,hc,hb,hs⟩ := h
  letI := hK
  refine ⟨K,hK,u/d,?_,hD.trans (Nat.le_add_right ..),c*d,mul_pos hc hd,?_,?_⟩
  · change (u:ℂ)/(d:ℂ)=_;rw [hu]
  · rw [pow_add];exact Nat.mul_le_mul hb he
  rw [Nat.cast_mul,mul_assoc,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hd.ne')]
  exact hs.mono (Nat.le_add_right ..)

/-- The inverse parameter can be cleared with an integer whose logarithm
is bounded by a fixed polynomial in the degree and log of the Hecke index. -/
theorem separate_finite (f : RationalChart) (hv : f.Valid)
    (hx : f.R.eval 0 = 0) (hy : f.T.eval 0 ≠ 0) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (s : K) {N : ℕ},
      0 < N → f.Good s → f.X s+768 ∉ Andre.singular →
      Correspondence N (f.X s+768) (f.Y s+768) →
      ∃ D : ℕ, 0 < D ∧ Real.log D ≤ A*((Module.finrank ℚ K:ℝ)*(1+Real.log N))^224 ∧
        IsIntegral ℤ ((D:ℂ)/(s:ℂ)) := by
  let c := f.T.eval 0 / f.P.eval 0
  let t := f.Q.eval 0 / f.T.eval 0
  obtain ⟨d,hd,h₁⟩ := f.pole_approx hv hx hy
  obtain ⟨B,hB,h₂⟩ := f.parameter hv c 1
  obtain ⟨C,hC,h₃⟩ := Schneider.Tate.finite_discriminant_bound (mem_algebraicClosure_iff.mp t.property)
  let A := ((C:ℝ)*(1+13*B)^224+2)*Real.log d
  refine ⟨max A 1,le_max_right ..,?_⟩
  intro K _ s N hN hs ho he
  obtain ⟨z,hz,hx',M,hM,hy'⟩ := he
  have hi : f.X s = Delta.J z := (add_right_cancel hx').symm
  have hj : f.Y s = Delta.J (frac M z) := (add_right_cancel hy').symm
  obtain ⟨m,hm,hb,hq⟩ := h₂ K s hs hN hM hz ho hi hj
  let k := C*(1+13*m)^224
  have hk : 0 < k := by unfold k;positivity
  refine ⟨d^(k+2),by positivity,?_,?_⟩
  · let T := (Module.finrank ℚ K:ℝ)*(1+Real.log N)
    have ht : 1 ≤ T := one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr Module.finrank_pos)
      (le_add_of_nonneg_right (Real.log_nonneg (Nat.one_le_cast.mpr hN)))
    rw [mul_assoc] at hm
    change (m:ℝ) ≤ B*T at hm
    have he : 1+13*(m:ℝ) ≤ (1+13*B)*T := by linarith
    have hk' : (k:ℝ) ≤ (C:ℝ)*(1+13*B)^224*T^224 := by
      unfold k
      push_cast
      rw [mul_assoc,←mul_pow]
      gcongr
    have ht' : (k:ℝ)+2 ≤ ((C:ℝ)*(1+13*B)^224+2)*T^224 := by
      rw [add_mul]
      exact add_le_add hk' (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ ht))
    rw [Nat.cast_pow,Real.log_pow,Nat.cast_add,Nat.cast_ofNat]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left A 1) (by positivity))
    change _ ≤ A*T^224
    unfold A
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right ht' (Real.log_nonneg (Nat.one_le_cast.mpr hd))
  rw [Nat.cast_pow]
  change _ ∈ (integralClosure ℤ ℂ).toSubring
  by_contra hn
  obtain ⟨V,_,hV⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hn
  obtain ⟨ht,e,he',hV⟩ := h₁ V hk hs hN hM hz hi hj hV
  have hp := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors he') hN
  have hN' : N ≤ 2^m := by rw [one_mul] at hq;exact_mod_cast hq
  have he'' : e^12 ≤ 2^(m*12) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left ((Nat.le_of_dvd hN (Nat.dvd_of_mem_divisors he')).trans hN') _
  have hu := div_nat hb (pow_pos hp 12) he''
  rw [Nat.cast_pow,show m+m*12=13*m by omega] at hu
  exact h₃ hu le_rfl V ht hV

end
end ZilberPink.Legendre.CM.Node.HeckeTarget.RationalChart
