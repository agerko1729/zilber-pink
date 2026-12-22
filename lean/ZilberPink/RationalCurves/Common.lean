import ZilberPink.HeckeRatio.FinitePlaces
import ZilberPink.RationalCurves.Poles

/-!
# Algebraic jets of the weighted discriminant at a joint pole

At a pole of both invariant functions, multiply the discriminant
ratio by the ratio of their denominators. The resulting quotient
is regular even when the pole orders differ.
-/

namespace ZilberPink.Legendre.CM.DiscPart.Joint

open Filter Polynomial Node.HeckeTarget
open scoped Topology
noncomputable section

private def a (k : ℕ) : Coeff :=
  ⟨advance k (poly k),mem_algebraicClosure_iff.mpr
    (show IsIntegral ℚ _ from (show IsIntegral ℤ _ from advance_mem k).tower_top).isAlgebraic⟩

def jet (T p : Polynomial Coeff) : ℕ → Polynomial Coeff
  | 0 => 1
  | k+1 => p * jet T p k + C (a k)*T^(k+1)

def num (T : Polynomial Coeff) (k : ℕ) (p q : Polynomial Coeff) := p^(k+1) * jet T q k

variable {R T p q : Polynomial Coeff} {z w x y r : ℂ}

theorem jet_eq (h : aeval r p = aeval r T*x) (k : ℕ) :
    aeval r (jet T p k) = (aeval r T)^k * (poly k).eval x := by
  induction k with
  | zero => simp [jet,poly]
  | succ k ih =>
    rw [jet,map_add,map_mul,map_mul,aeval_C,map_pow,h,ih,poly,eval_add,eval_mul,eval_X,eval_C]
    change _ + advance k (poly k)*_ = _
    ring

theorem jet_zero (ht : T.eval 0 = 0) (p : Polynomial Coeff) (k : ℕ) :
    (jet T p k).eval 0 = p.eval 0 ^ k := by
  induction k with
  | zero => simp [jet]
  | succ k ih => simp [jet,ih,pow_succ',ht]

theorem num_zero (ht : T.eval 0 = 0) (k : ℕ) (p q : Polynomial Coeff) :
    (num T k p q).eval 0 = p.eval 0 ^ (k+1) * q.eval 0 ^ k := by
  simp [num,jet_zero ht]

theorem num_eval (k : ℕ) (hp : aeval r p = aeval r R*x) (hq : aeval r q = aeval r T*y) :
    aeval r (num T k p q) = (aeval r R*x)^(k+1) * (aeval r T)^k * (poly k).eval y := by
  rw [num,map_mul,map_pow,hp,jet_eq hq,mul_assoc]

theorem num_ratio (k : ℕ) (hp : aeval r p = aeval r R*x) (hq : aeval r q = aeval r T*y)
    (hr : aeval r R ≠ 0) (ht : aeval r T ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0) (hk : part k x ≠ 0) :
    aeval r (num T k p q) / aeval r (num R k q p)
        = aeval r p / aeval r q * (part k y / part k x) := by
  have hn : (poly k).eval x ≠ 0 := by intro h; simp [part,h] at hk
  rw [num_eval k hp hq,num_eval k hq hp,hp,hq]
  simp only [part,mul_pow,pow_succ]
  field_simp

private theorem val0 (p : Polynomial Coeff) :
    aeval (0:ℂ) p = (p.eval 0:Coeff) := by
  simp [aeval_def,coeff_zero_eq_eval_zero]

private theorem limit (p : Polynomial Coeff) :
    Tendsto (fun r : ℂ => aeval r p) (𝓝[≠] 0) (𝓝 ((p.eval 0:Coeff):ℂ)) := by
  rw [← val0]
  exact (p.continuous_aeval.tendsto 0).mono_left nhdsWithin_le_nhds

private theorem expand (k : ℕ) (F : Polynomial Coeff) (h : ¬ X^(k+1) ∣ F) :
    ∃ i ≤ k, ∃ G : Polynomial Coeff, G.eval 0 ≠ 0 ∧ F = X^i * G := by
  induction k generalizing F with
  | zero =>
    refine ⟨0,le_rfl,F,?_,by simp⟩
    simpa [X_dvd_iff,coeff_zero_eq_eval_zero] using h
  | succ k ih =>
    by_cases he : F.eval 0 = 0
    · obtain ⟨A,rfl⟩ := X_dvd_iff.mpr (F.coeff_zero_eq_eval_zero.trans he)
      obtain ⟨i,hi,G,hg,rfl⟩ := ih A (fun ⟨H,hH⟩ => h ⟨H,by rw [hH,pow_succ' _ (k+1),mul_assoc]⟩)
      exact ⟨i+1,by omega,G,hg,by rw [pow_succ',mul_assoc]⟩
    · exact ⟨0,Nat.zero_le _,F,he,by simp⟩

private theorem num_disc (k : ℕ) {D : ℂ}
    (hx : aeval r p = aeval r R*Delta.J z) (hy : aeval r q = aeval r T*Delta.J w)
    (h : aeval r R * Delta.disc w = D * aeval r T * Delta.disc z) :
    aeval r (num T k p q) - D*aeval r (num R k q p) =
      (aeval r R)^k * D * (aeval r q)^(k+1)*remainder k (poly k) z -
      (aeval r T)^k * (aeval r p)^(k+1)*remainder k (poly k) w := by
  rw [num_eval k hx hy,num_eval k hy hx,remainder,remainder,hx,hy]
  linear_combination (aeval r R * aeval r T)^k * (Delta.J z * Delta.J w)^(k+1)*h

private theorem rem_limit {z : ℂ → ℂ}
    (hz : Tendsto (fun r => (z r).im) (𝓝[≠] 0) atTop) (k : ℕ) :
    Tendsto (fun r => remainder k (poly k) (z r)) (𝓝[≠] 0) (𝓝 0) := by
  have h : Tendsto z (𝓝[≠] 0) cusp := tendsto_comap_iff.mpr hz
  simpa only [Function.comp_def,cleared,pow_zero,one_mul] using (remainder_term k).limit.comp h

def leader (p q : Polynomial Coeff) := p.eval 0 / q.eval 0

structure Germ (R T p q : Polynomial Coeff) where
  pole : R.eval 0 = 0
  pole' : T.eval 0 = 0
  source : p.eval 0 ≠ 0
  target : q.eval 0 ≠ 0
  z : ℂ → ℂ
  w : ℂ → ℂ
  W : ℂ → ℂ
  high_z : Tendsto (fun r => (z r).im) (𝓝[≠] 0) atTop
  high_w : Tendsto (fun r => (w r).im) (𝓝[≠] 0) atTop
  values : ∀ᶠ r in 𝓝[≠] (0:ℂ), aeval r p = aeval r R * Delta.J (z r) ∧
    aeval r q = aeval r T * Delta.J (w r) ∧ aeval r R * Node.disc (w r) = W r * aeval r T * Node.disc (z r)
  analytic : AnalyticAt ℂ W 0
  varies : ¬ ∀ᶠ r in 𝓝[≠] (0:ℂ), W r = (leader p q:ℂ)

theorem Germ.witness (M : Germ R T p q) :
    ∃ k i, 0 < i ∧ i ≤ k ∧ ∃ G : Polynomial Coeff, G.eval 0 ≠ 0 ∧
      num T k p q - C (leader p q) * num R k q p = X^i * G := by
  let c := leader p q
  have hc : c*q.eval 0 = p.eval 0 := div_mul_cancel₀ _ M.target
  have ha : AnalyticAt ℂ (fun r => M.W r - (c:ℂ)) 0 := M.analytic.sub analyticAt_const
  have hn : ¬ ∀ᶠ r in 𝓝 (0:ℂ), M.W r - (c:ℂ) = 0 :=
    fun h => M.varies ((h.filter_mono nhdsWithin_le_nhds).mono fun _ h => sub_eq_zero.mp h)
  obtain ⟨k,g,hg,hg₀,hge⟩ := ha.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hn
  let F := num T k p q - C c * num R k q p
  have hF : F.eval 0 = 0 := by
    simp only [F,eval_sub,eval_mul,eval_C,num_zero M.pole,num_zero M.pole',pow_succ]
    rw [←hc]
    ring
  have h : ¬ X^(k+1) ∣ F := by
    rintro ⟨H,hH⟩
    obtain ⟨U,hU⟩ := X_dvd_iff.mpr (R.coeff_zero_eq_eval_zero.trans M.pole)
    obtain ⟨V,hV⟩ := X_dvd_iff.mpr (T.coeff_zero_eq_eval_zero.trans M.pole')
    let f := fun r : ℂ => aeval r (num R k q p) * g r
    let v := fun r : ℂ => (aeval r U)^k * M.W r*(aeval r q)^(k+1)*remainder k (poly k) (M.z r)
                                - (aeval r V)^k*(aeval r p)^(k+1)*remainder k (poly k) (M.w r)
    have hu : (fun r => f r + v r) =ᶠ[𝓝[≠] (0:ℂ)] (fun r => r * aeval r H) := by
      filter_upwards [M.values,hge.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin,
        M.high_z.eventually (eventually_gt_atTop 0),M.high_w.eventually (eventually_gt_atTop 0)]
        with r h hh hr hz hw
      have disc (a : ℂ) (ha : 0 < a.im) : Node.disc a = Delta.disc a := by
        rw [Node.disc,Node.lift,UpperHalfPlane.ofComplex_apply_of_im_pos ha]
        rfl
      have hd := h.2.2
      rw [disc _ hz,disc _ hw] at hd
      have hd' := num_disc k h.1 h.2.1 hd
      have hr' : r ≠ 0 := hr
      have ht := congrArg (aeval r) hH
      dsimp only [F] at ht
      rw [map_sub,map_mul,aeval_C,map_mul,map_pow,aeval_X,show (algebraMap Coeff ℂ) c = (c:ℂ) from rfl] at ht
      rw [show aeval r R = r*aeval r U by rw [hU,map_mul,aeval_X],
        show aeval r T = r*aeval r V by rw [hV,map_mul,aeval_X],mul_pow,mul_pow] at hd'
      simp only [sub_zero,smul_eq_mul] at hh
      apply mul_left_cancel₀ (pow_ne_zero k hr')
      unfold f v
      linear_combination ht - hd' - aeval r (num R k q p)*hh
    have hid : Tendsto (fun r : ℂ => r) (𝓝[≠] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    have he : 𝓝[≠] (0:ℂ) ≤ 𝓝 0 := nhdsWithin_le_nhds
    have hg' := hg.continuousAt.tendsto.mono_left he
    have hR := M.analytic.continuousAt.tendsto.mono_left he
    have hv : Tendsto v (𝓝[≠] 0) (𝓝 0) := by
      simpa only [mul_zero,sub_self] using
        (((((limit U).pow k).mul hR).mul ((limit q).pow (k+1))).mul (rem_limit M.high_z k)).sub
          ((((limit V).pow k).mul ((limit p).pow (k+1))).mul (rem_limit M.high_w k))
    have hf := ((limit (num R k q p)).mul hg').add hv
    have ht := tendsto_nhds_unique (hf.congr' hu) (hid.mul (limit H))
    have hb : ((num R k q p).eval 0:Coeff) ≠ 0 := by simp [num_zero M.pole,M.source,M.target]
    have hb' : (((num R k q p).eval 0:Coeff):ℂ) ≠ 0 := by exact_mod_cast hb
    simp [hb',hg₀] at ht
  obtain ⟨i,hi,G,hG,hh⟩ := expand k F h
  refine ⟨k,i,Nat.pos_of_ne_zero ?_,hi,G,hG,hh⟩
  intro hi'
  simp [hi',hh,hG] at hF

end
end ZilberPink.Legendre.CM.DiscPart.Joint

/-!
# Valuation bound at a rational common pole

The multiplier difference at one divisor of the index clears a
fixed multiple of the parameter. If the difference itself vanishes,
the first nonconstant coefficient gives a bound with the divisor alone.
-/

namespace ZilberPink.Legendre.CM.DiscPart.Joint

open Node.HeckeTarget Polynomial
open Plane (clear)
noncomputable section

variable {R T p q : Polynomial Coeff}

section
variable {V : ValuationSubring ℂ} {t a b x y : ℂ}

private theorem ratio (hx : UnitBound V a x) (hy : UnitBound V b y) :
    UnitBound V (a*b) (x/y) := by
  refine ⟨div_ne_zero hx.ne hy.ne,?_,?_⟩
  · convert V.toSubring.mul_mem hx.direct hy.inverse using 1;ring
  · convert V.toSubring.mul_mem hx.inverse hy.direct using 1
    simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
    ring

/-- If the constant terms agree, invert the first nonconstant coefficient. -/
private theorem unit_extract {k i : ℕ} (hi : 0 < i) (hk : i ≤ k)
    (ht : t ∉ V) (ha : a ∈ V) (hb : b ∈ V) (hx : UnitBound V (a^2) x)
    (he : a^(k+3)*t^(k+1)*(y-b*t⁻¹^i*x) ∈ V) :
    a^(k+5)*t*(if y = 0 then b else y) ∈ V := by
  have ht' := V.nonunits_subset (inv_small V ht)
  have hn := pole_ne V ht
  have ha' := V.toSubring.pow_mem ha
  split_ifs with h
  · rw [h,zero_sub] at he
    have h' := V.toSubring.mul_mem (V.toSubring.mul_mem (V.toSubring.neg_mem he) hx.inverse)
      (V.toSubring.pow_mem ht' (k-i))
    convert h' using 1
    rw [show t^(k+1) = t^(k-i)*t^i*t by rw [←pow_add,Nat.sub_add_cancel hk,pow_succ],
      show k+5 = (k+3)+2 by omega,pow_add a (k+3),inv_pow,inv_pow]
    field_simp [hx.ne]
  · have hu := V.toSubring.mul_mem he (V.toSubring.mul_mem (ha' 2) (V.toSubring.pow_mem ht' k))
    have hv := V.toSubring.mul_mem (V.toSubring.mul_mem (ha' (k+3)) hb)
      (V.toSubring.mul_mem hx.direct (V.toSubring.pow_mem ht' (i-1)))
    convert V.toSubring.add_mem hu hv using 1
    rw [show t⁻¹^i = t⁻¹^(i-1)*t⁻¹ by rw [←pow_succ,Nat.sub_add_cancel hi],
      show k+5 = (k+3)+2 by omega,pow_add a (k+3),pow_succ t k,inv_pow t k]
    field_simp;ring

end

private theorem square_bound {V : ValuationSubring ℂ} {a x : ℂ} (ha : a ∈ V)
    (hx : UnitBound V a x) : UnitBound V (a^2) x := by
  refine ⟨hx.ne,?_,?_⟩
  · rw [pow_two,mul_assoc];exact V.toSubring.mul_mem ha hx.direct
  · rw [pow_two,mul_div_assoc];exact V.toSubring.mul_mem ha hx.inverse

private theorem at_pole {V : ValuationSubring ℂ} {a t b x : ℂ}
    (ht : a^2*t ∉ V) (hb : a*t*b ∈ V) (hx : UnitBound V a (b*x)) :
    x ∉ V ∧ (a^2*t)/x ∈ V := by
  obtain ⟨hb',hx'⟩ := mul_ne_zero_iff.mp hx.ne
  have hv : (a^2*t)/x ∈ V := by
    convert V.toSubring.mul_mem hb hx.inverse using 1
    field_simp
  exact ⟨fun h => ht (by simpa [hx'] using V.toSubring.mul_mem hv h),hv⟩

private theorem pole_step {N k i : ℕ} (hi : 0 < i) (hik : i ≤ k) (hN : 0 < N)
    {A : MatZ} (hA : A.det = N) {z t a : ℂ} (hz : 0 < z.im)
    (G : Polynomial Coeff) (c : Coeff)
    (he : num T k p q - C c * num R k q p = X^i * G)
    (hx : aeval t⁻¹ p = aeval t⁻¹ R*Delta.J z) (hy : aeval t⁻¹ q = aeval t⁻¹ T*Delta.J (frac A z))
    (V : ValuationSubring ℂ) (ha : a ∈ V) (ht : a^2*t ∉ V) (hR : a*t*aeval t⁻¹ R ∈ V) (hT : a*t*aeval t⁻¹ T ∈ V)
    (hp : UnitBound V a (aeval t⁻¹ p)) (hq : UnitBound V a (aeval t⁻¹ q))
    (hg : UnitBound V a (aeval t⁻¹ G)) (hb : UnitBound V a (aeval t⁻¹ (num R k q p))) :
    ∃ e ∈ N.divisors, (a^2)^(k+5)*t*clear e c (aeval t⁻¹ R/aeval t⁻¹ T*multiplier N A z) ∈ V := by
  let s := a^2
  have hs : s ∈ V := V.toSubring.pow_mem ha _
  have ht' : t ∉ V := fun h => ht (V.toSubring.mul_mem hs h)
  have htn : aeval t⁻¹ T ≠ 0 := (mul_ne_zero_iff.mp (hy ▸ hq.ne)).1
  have hr : aeval t⁻¹ R ≠ 0 := (mul_ne_zero_iff.mp (hx ▸ hp.ne)).1
  let x := Delta.J z
  let y := Delta.J (frac A z)
  let U := aeval t⁻¹ R/aeval t⁻¹ T*multiplier N A z
  let l := aeval t⁻¹ p/aeval t⁻¹ q
  let v := aeval t⁻¹ G / aeval t⁻¹ (num R k q p)
  obtain ⟨hx',hxv⟩ := at_pole ht hR (hx ▸ hp)
  obtain ⟨hy',hyv⟩ := at_pole ht hT (hy ▸ hq)
  have hv : UnitBound V (s^2) v := by rw [pow_two];exact ratio (square_bound ha hg) (square_bound ha hb)
  have hxy : UnitBound V (s^2) l := by rw [pow_two];exact ratio (square_bound ha hp) (square_bound ha hq)
  have hx₀ : x ≠ 0 := pole_ne V hx'
  have hy₀ : y ≠ 0 := pole_ne V hy'
  have h' : l*(part k y/part k x) = (c:ℂ)+t⁻¹^i*v := by
    unfold l
    rw [←num_ratio k hx hy hr htn hx₀ hy₀ (part_unit V k hx').2.1,div_eq_iff hb.ne]
    have h := congrArg (aeval t⁻¹) he
    rw [map_sub,map_mul,aeval_C,map_mul,map_pow,aeval_X] at h
    rw [add_mul,mul_assoc,show v*_ = aeval t⁻¹ G from div_mul_cancel₀ _ hb.ne]
    exact sub_eq_iff_eq_add'.mp h
  obtain ⟨e,he',h⟩ := approximate hN V k hA hz hx' hy'
  let b := (e:ℂ)^12
  refine ⟨e,he',unit_extract (y:=U-b*c) hi hik ht' hs (V.toSubring.pow_mem (natCast_mem V.toSubring e) 12) hv ?_⟩
  have hu := V.toSubring.mul_mem (h (s*t) hxv hyv) hxy.direct
  change (s*t)^(k+1)*(multiplier N A z*y/x-b*(part k y/part k x))*(s^2*l) ∈ V at hu
  convert hu using 1
  rw [show k+3 = (k+1)+2 by omega,pow_add s (k+1),mul_pow]
  have h'' : multiplier N A z*y/x*l = U := by
    unfold l U
    rw [hx,hy]
    change multiplier N A z*y/x*(aeval t⁻¹ R*x/(aeval t⁻¹ T*y)) = _
    field_simp
  linear_combination s^(k+1)*s^2*t^(k+1)*b*h' - s^(k+1)*s^2*t^(k+1)*h''

theorem denominator_bound (ht : T.eval 0 = 0) :
    ∃ c : ℕ, 0 < c ∧ ∀ {B : ℕ}, c ∣ B → ∀ {V : ValuationSubring ℂ} {t : ℂ}, t ∉ V →
      (B:ℂ)*t*aeval t⁻¹ T ∈ V := by
  obtain ⟨U,hU⟩ := X_dvd_iff.mpr (T.coeff_zero_eq_eval_zero.trans ht)
  obtain ⟨c,hc,h⟩ := disk_integral U
  refine ⟨c,hc,fun {B} ⟨a,ha⟩ {V t} ht => ?_⟩
  have hi := h V.toSubring (fun _ h => integral_mem V h) _ (V.nonunits_subset (inv_small V ht))
  convert V.toSubring.mul_mem (natCast_mem V.toSubring a) hi using 1
  rw [hU,map_mul,aeval_X,ha,Nat.cast_mul]
  field_simp [pole_ne V ht]

theorem Germ.local_clear (M : Germ R T p q) :
    ∃ D : ℕ, 0 < D ∧ ∀ {N : ℕ} {A : MatZ} {z t : ℂ}, 0 < N → A.det = N → 0 < z.im →
      aeval t⁻¹ p = aeval t⁻¹ R * Delta.J z → aeval t⁻¹ q = aeval t⁻¹ T * Delta.J (frac A z) →
      ∀ V : ValuationSubring ℂ, (D:ℂ)*t ∉ V →
        ∃ e ∈ N.divisors, (D:ℂ)*t*clear e (leader p q) (aeval t⁻¹ R/aeval t⁻¹ T*multiplier N A z) ∈ V := by
  obtain ⟨k,i,hi,hik,G,hG,he⟩ := M.witness
  have hR : (num R k q p).eval 0 ≠ 0 := by simp [num_zero M.pole,M.source,M.target]
  obtain ⟨a,ha,h₁⟩ := unit_bound _ M.source
  obtain ⟨b,hb,h₂⟩ := unit_bound _ M.target
  obtain ⟨g,hg,h₃⟩ := unit_bound _ hG
  obtain ⟨r,hr,h₄⟩ := unit_bound _ hR
  obtain ⟨c,hc,h₅⟩ := denominator_bound M.pole
  obtain ⟨d,hd,h₆⟩ := denominator_bound M.pole'
  let B := ((a*b)*(g*r))*(c*d)
  have hcd : c*d ∣ B := dvd_mul_left _ _
  have hl : (a*b)*(g*r) ∣ B := dvd_mul_right _ _
  have hab := (dvd_mul_right _ _).trans hl
  have hgr := (dvd_mul_left _ _).trans hl
  refine ⟨(B^2)^(k+5),by unfold B;positivity,fun {N A z t} hN hA hz hx hy V ht => ?_⟩
  have hB := natCast_mem V.toSubring B
  rw [Nat.cast_pow,Nat.cast_pow] at ht ⊢
  have ht₂ : (B:ℂ)^2*t ∉ V := by
    intro h
    apply ht
    rw [show k+5=(k+4)+1 by omega,pow_succ,mul_assoc]
    exact V.toSubring.mul_mem (V.toSubring.pow_mem (V.toSubring.pow_mem hB _) _) h
  have ht' : (B:ℂ)*t ∉ V := fun h => ht₂ (by rw [pow_two,mul_assoc];exact V.toSubring.mul_mem hB h)
  have ht₀ : t ∉ V := fun h => ht' (V.toSubring.mul_mem hB h)
  exact pole_step hi hik hN hA hz _ _ he hx hy V hB ht₂
    (h₅ ((dvd_mul_right _ _).trans hcd) ht₀)
    (h₆ ((dvd_mul_left _ _).trans hcd) ht₀)
    (h₁ ((dvd_mul_right _ _).trans hab) ht')
    (h₂ ((dvd_mul_left _ _).trans hab) ht')
    (h₃ ((dvd_mul_right _ _).trans hgr) ht')
    (h₄ ((dvd_mul_left _ _).trans hgr) ht')

end
end ZilberPink.Legendre.CM.DiscPart.Joint

/-!
# Integrality and bounds for the conjugates of a weighted multiplier

The argument also covers quadratic periods. The number field used
to compare conjugates may include the slash multiplier itself.
-/

namespace ZilberPink.Legendre.CM.Node.HeckeTarget

noncomputable section

theorem weighted_conjugates {D : ℕ} {L : ℝ} (hD : 0 < D) (hL : 1 ≤ L) :
    ∃ B : ℝ, 0 < B ∧ ∀ {N : ℕ} {A : MatZ} {z r : ℂ}, 0 < N → A.det = N → 0 < z.im →
      IsAlgebraic ℚ (Delta.J z) → IsAlgebraic ℚ (Delta.J (frac A z)) →
      r ≠ 0 → IsAlgebraic ℚ r → Weights D L (Delta.J z) (Delta.J (frac A z)) r →
      IsIntegral ℤ ((D:ℂ)*(r*DiscPart.multiplier N A z)) ∧
        ∀ σ : ℂ ≃+* ℂ, ‖σ (r*DiscPart.multiplier N A z)‖ ≤ B*(N:ℝ)^12 := by
  obtain ⟨G,hG,hg⟩ := target_conjugate_bound
  refine ⟨G*L,by positivity,fun {N A z r} hn ha hz hx hy hr hr' h => ?_⟩
  have hu := integral_of_comparison hn ha hz h.1
  rw [mul_assoc] at hu
  refine ⟨hu,fun σ => ?_⟩
  let a := Delta.J z
  let b := Delta.J (frac A z)
  let c := slash A z
  have hc : IsIntegral ℚ c := by
    have he : IsIntegral ℚ ((D:ℂ)*(r*((N:ℂ)^12*c))) := hu.tower_top
    have hi (d : ℕ) : IsIntegral ℚ (d : ℂ) := by
      simpa using (isIntegral_algebraMap (A := ℂ) (x := (d : ℚ)))
    convert ((((hi D).mul hr'.isIntegral).mul ((hi N).pow 12)).inv).mul he using 1
    have h₁ : (N:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    have h₂ : (D:ℂ) ≠ 0 := by exact_mod_cast hD.ne'
    field_simp
  let K := IntermediateField.adjoin ℚ {a,b,c}
  have : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_adjoin (by
    rintro _ (rfl|rfl|rfl)
    · exact hx.isIntegral
    · exact hy.isIntegral
    exact hc)
  have : NumberField K := NumberField.of_module_finite ℚ _
  let x : K := ⟨a,IntermediateField.subset_adjoin ℚ _ (by simp)⟩
  let y : K := ⟨b,IntermediateField.subset_adjoin ℚ _ (by simp)⟩
  let v : K := ⟨c,IntermediateField.subset_adjoin ℚ _ (by simp)⟩
  have hp : 0 < A.det := by rw [ha];exact_mod_cast hn
  have ht := hg K x y v A z hp hz rfl rfl rfl (σ.toRingHom.comp (algebraMap K ℂ))
  change ‖σ c‖ * max ‖σ b‖ 1 ≤ G * max ‖σ a‖ 1 at ht
  have hu : ‖σ r‖*‖σ c‖ ≤ G*L := by
    apply le_of_mul_le_mul_right _ (show 0 < max ‖σ b‖ 1 from zero_lt_one.trans_le (le_max_right ..))
    calc
      _ = ‖σ r‖ * (‖σ c‖ * max ‖σ b‖ 1) := mul_assoc ..
      _ ≤ ‖σ r‖ * (G * max ‖σ a‖ 1) := mul_le_mul_of_nonneg_left ht (norm_nonneg _)
      _ = G*(‖σ r‖ * max ‖σ a‖ 1) := by ring
      _ ≤ G*(L * max ‖σ b‖ 1) := mul_le_mul_of_nonneg_left (h.2 σ) hG.le
      _ = _ := (mul_assoc ..).symm
  change ‖σ (r*((N:ℂ)^12*c))‖ ≤ _
  rw [map_mul,map_mul,map_pow,map_natCast,norm_mul,norm_mul,norm_pow,Complex.norm_natCast,
    mul_comm ((N:ℝ)^12),←mul_assoc]
  exact mul_le_mul_of_nonneg_right hu (by positivity)

end
end ZilberPink.Legendre.CM.Node.HeckeTarget

/-!
# A subpower denominator bound at a common pole

At every Hecke match, an algebraic integer with conjugates of
logarithmic size O(N^ε) clears the reciprocal parameter.
-/

namespace ZilberPink.Legendre.CM.Node.HeckeTarget.RationalChart

open Polynomial DiscPart.Joint
open scoped Topology
noncomputable section

private theorem numerator {p d : Polynomial Coeff}
    (h : IsCoprime p d) (hd : d.eval 0 = 0) : p.eval 0 ≠ 0 := by
  intro hp
  obtain ⟨a,b,he⟩ := h
  have hh := congrArg (eval 0) he
  simp [hp,hd] at hh

theorem joint_bound (f : RationalChart) (h : f.Valid) (hf : f.Free)
    (hp : f.R.eval 0 = 0) (hq : f.T.eval 0 = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {s : ℂ} {N : ℕ} {A : MatZ} {z : ℂ},
      f.Good s → 0 < N → A.det = N → 0 < z.im →
      f.X s = Delta.J z → f.Y s = Delta.J (frac A z) →
      ∃ c : ℂ, c ≠ 0 ∧ IsIntegral ℤ c ∧ IsIntegral ℤ (c*s⁻¹) ∧
        ∀ σ : ℂ ≃+* ℂ, ‖σ c‖ ≤ Real.exp (C*(N:ℝ)^ε) := by
  obtain ⟨v,w,U,hv,hw,ha,he,hn⟩ := common_germs h hf hp hq
  let g : Germ f.R f.T f.P f.Q :=
    ⟨hp,hq,numerator h.1 hp,numerator h.2.1 hq,v,w,U,hv,hw,by
      filter_upwards [he] with s hs
      obtain ⟨⟨h₁,h₂⟩,hx,hy,hd⟩ := hs
      refine ⟨((div_eq_iff h₁).mp hx).trans (mul_comm ..),
        ((div_eq_iff h₂).mp hy).trans (mul_comm ..),?_⟩
      unfold weight at hd
      rw [div_mul_eq_mul_div,div_eq_iff h₂] at hd
      exact hd.trans (mul_right_comm ..),ha,hn _⟩
  obtain ⟨b,L,hb,hL,hb'⟩ := rational_weights f.P f.R f.Q f.T h.2.1 h.2.2.2.2.1.le 1
  obtain ⟨M,hM,hM'⟩ := weighted_conjugates hb hL
  obtain ⟨d,hd,hd'⟩ := g.local_clear
  obtain ⟨C,hC,hC'⟩ := DiscPart.Plane.cost_product hb hM.le hε {leader f.P f.Q} d hd
  refine ⟨C,hC,fun {s N A z} hs hN hA hz hx hy => ?_⟩
  have hal := algebraic_match h hf hN hs ⟨z,hz,by rw [hx],A,hA,by rw [hy]⟩
  have hr : Weights b L (Delta.J z) (Delta.J (frac A z)) (f.weight s) := by
    rw [←hx,←hy]
    simpa [weight,X,Y] using hb' s hs.1 hs.2
  have hx' : IsAlgebraic ℚ (Delta.J z) := hx ▸ alg_div (alg_value hal f.P) (alg_value hal f.R)
  have hy' : IsAlgebraic ℚ (Delta.J (frac A z)) := hy ▸ alg_div (alg_value hal f.Q) (alg_value hal f.T)
  obtain ⟨hi,hu⟩ := hM' hN hA hz hx' hy' (div_ne_zero hs.1 hs.2)
    (alg_div (alg_value hal f.R) (alg_value hal f.T)) hr
  refine hC' _ _ _ hN hi hu ?_
  have he₁ : aeval s⁻¹⁻¹ f.P = aeval s⁻¹⁻¹ f.R * Delta.J z := by
    rw [inv_inv]; exact ((div_eq_iff hs.1).mp hx).trans (mul_comm ..)
  have he₂ : aeval s⁻¹⁻¹ f.Q = aeval s⁻¹⁻¹ f.T * Delta.J (frac A z) := by
    rw [inv_inv]; exact ((div_eq_iff hs.2).mp hy).trans (mul_comm ..)
  simpa [DiscPart.Plane.factors] using hd' hN hA hz he₁ he₂

end
end ZilberPink.Legendre.CM.Node.HeckeTarget.RationalChart
