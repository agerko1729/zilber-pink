import ZilberPink.EllipticPeriods.VectorField
import ZilberPink.EllipticPeriods.VectorInterpolation
import ZilberPink.EllipticPeriods.VectorOrder
import ZilberPink.EllipticPeriods.Discriminant

/-!
# Separating the period ratio of a fixed non-CM lattice

Only the field of the approximant varies. The comparison on
an entire small disk allows the vanishing order to enter
linearly, even for a polynomial with repeated factors.
-/

namespace ZilberPink.Schneider.ExpPeriod.Vector

open Filter RatioLog
open scoped Topology
noncomputable section

variable (D : Curve)

private def germ (u : D.Center) : Germ where
  L := D.L
  w := D.w
  u := u.z
  hw := D.hw
  regular := u.regular
  alg_g := D.algebraic₂
  alg_x := u.hx_alg
  alg_y := u.hy_alg

theorem eventually_separated :
    ∀ᶠ m : ℕ in atTop, ∀ β : ℂ, Bounded β m m → (b (m^216))⁻¹ < ‖β-D.tau‖ := by
  obtain ⟨u⟩ := D.exists_center
  obtain ⟨n,hn⟩ := eventually_atTop.mp (D.extrapolation u.regular)
  have hp : 0 < D.tau.im := D.positive
  filter_upwards [(germ D u).fields,cube_scales,power_large ‖D.w‖ 0,power_large D.tau.im⁻¹ 0,
    eventually_ge_atTop n] with m hfield h hw hp' hm β hb
  rw [pow_zero,mul_one] at hw hp'
  by_contra! herr
  have hβ : 0 < β.im := by
    have hi : m ≤ m^216 := Nat.le_self_pow (by decide) m
    have hh := (inv_lt_comm₀ (b_pos _) hp).mpr (hp'.trans_le (b_mono hi))
    have hy := (neg_le_abs (β-D.tau).im).trans (Complex.abs_im_le_norm (β-D.tau))
    rw [Complex.sub_im] at hy
    linarith only [herr,hh,hy]
  obtain ⟨K,hK,F,hdeg,hF⟩ := hfield β hb
  letI := hK
  have hi : m ≤ m^3 := Nat.le_self_pow (by decide) m
  obtain ⟨F',hF'⟩ := hF.enlarge hi
  have hM : F'.Matches (algebraMap K ℂ) D u.z β := by
    simpa only [Matches,Seed.Matches,Germ.x,Germ.y,Germ.h,germ,Curve.xFn,Curve.yFn,Curve.G,
      mul_zero,add_zero] using hF'
  have he : ‖β-D.tau‖ ≤ (b ((m^3)^72))⁻¹ := by rw [←pow_mul];exact herr
  apply hM.no_propagation h hdeg (hw.le.trans (b_mono hi)) hβ
  intro T c hT hT' hc hz r hr
  have R := h.room (h.pos hT) hT'
  have hs : m^3 ≤ (m^3)^2 := Nat.le_self_pow (by decide) _
  have hh := hn _ (hm.trans hi) _ _ _ _ T _ _ β c R hs h.card (h.allowance hT) he hc hz r hr
  exact (mul_le_mul_of_nonneg_left hh (b_pos _).le).trans_lt R.zero_error

private theorem binary (t : ℕ) : Real.exp (-(t:ℝ)) ≤ (b t)⁻¹ := by
  rw [Real.exp_neg]
  apply inv_anti₀ (b_pos t)
  unfold b
  rw [show (t:ℝ) = (t:ℝ)*1 by ring,Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) _

set_option exponentiation.threshold 1200 in
/-- A nonzero integral polynomial of linear size cannot be very
small throughout the disk. Its degree and the order H can be
arbitrarily large. Only the lattice is fixed. -/
theorem polynomial_lower :
    ∀ᶠ m : ℕ in atTop, ∀ {n H : ℕ} {p : Polynomial ℤ},
      m^1100 ≤ n → 0 < H → p ≠ 0 → Precision.LineApprox.size p ≤ (m:ℝ)^4*H →
      ∃ s : ℂ, ‖s-D.tau‖ ≤ Real.exp (-(32*Curve.gain n)) ∧ ‖s‖ ≤ (m:ℝ) ∧
        Real.exp (-((H:ℝ)*Curve.gain n))*Real.exp ((m:ℝ)^4*H) < ‖(Precision.LineApprox.poly p).eval s‖ := by
  obtain ⟨q,hq⟩ := eventually_atTop.mp (eventually_separated D)
  obtain ⟨r,hr⟩ := exists_nat_ge (‖D.tau‖+1)
  filter_upwards [eventually_ge_atTop q,eventually_ge_atTop r,eventually_ge_atTop 512,
    eventually_ge_atTop (2048*Module.finrank ℚ Precision.Gaussian.field)]
    with m hm hr' hb hc n H p hn hH hp hsize
  have hm' : 0 < m := lt_of_lt_of_le (by decide) hb
  have hn' : m^16 ≤ n := (Nat.pow_le_pow_right hm' (by decide : 16 ≤ 1100)).trans hn
  have hgain := Curve.le_gain ((one_le_pow₀ (show 1 ≤ m from hm')).trans hn')
  by_contra! he
  obtain ⟨β,d,hd,hβ,he'⟩ := Curve.approximation_of_disk hb hn' hH hp hsize (t:=D.tau) (by
    intro s hs
    have hi : ‖s-D.tau‖ ≤ 1 := hs.trans (Real.exp_le_one_iff.mpr (by linarith [Nat.cast_nonneg (α:=ℝ) n]))
    apply he s hs
    have ht := hr.trans (Nat.cast_le.mpr hr')
    linarith only [ht,hi,norm_sub_norm_le s D.tau])
  have hbound : d ≤ m^5 := by
    have hv : d ≤ 2048 * Module.finrank ℚ Precision.Gaussian.field * m^4 := by exact_mod_cast he'
    rw [show m^5 = m*m^4 by ring]
    exact hv.trans (Nat.mul_le_mul_right _ hc)
  have hj : m ≤ m^5 := Nat.le_self_pow (by decide) _
  have hstrict := hq (m^5) (hm.trans hj) β (hβ.mono hbound hbound)
  apply hstrict.not_ge
  apply hd.trans
  refine le_trans ?_ (binary _)
  rw [Real.exp_le_exp,neg_le_neg_iff,le_div_iff₀ (by positivity)]
  have hcost : (m^5)^216*(8*m^4) ≤ m^1100 := calc
    _ ≤ (m^5)^216*m^5 := Nat.mul_le_mul_left _ (by rw [show m^5 = m*m^4 by ring];exact Nat.mul_le_mul_right _ ((by decide : 8 ≤ 512).trans hb))
    _ = m^1085 := by rw [←pow_mul,←pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)
  apply le_trans _ hgain
  exact_mod_cast hcost.trans hn

end
end ZilberPink.Schneider.ExpPeriod.Vector

namespace ZilberPink.Schneider.ExpPeriod.Vector

open Filter CauchyJet RatioLog
open scoped Topology
noncomputable section

private theorem polynomial_cost (k t : ℕ) :
    ∃ e : ℕ, ∀ᶠ b : ℕ in atTop, ∀ H : ℕ,
      let L := Parameters.degree t (b^4)
      H ≤ L+(L+2)^6 → L+2*H+6 ≤ 2^b ∧ (((b^4)^k)^4)*H^2 ≤ b^e := by
  let a := 4*(2*t+6)
  let p := (a+1)*6
  refine ⟨4*k*4+(p+1)*2,?_⟩
  filter_upwards [eventually_ge_atTop 3,power_large 11 p] with b hb hc H
  change ∀ _ : H ≤ _+_,_
  let L := Parameters.degree t (b^4)
  intro hH
  have hs : 11*b^p ≤ 2^b := by unfold RatioLog.b at hc;exact_mod_cast hc.le
  have hl : L = b^a := by unfold L Parameters.degree a;rw [pow_mul]
  have hl' : 1 ≤ L := hl.symm ▸ one_le_pow₀ (by omega : 1 ≤ b)
  have hu : L+2 ≤ b^(a+1) := by
    rw [pow_succ,←hl]
    nlinarith only [hl',hb]
  have hv : (L+2)^6 ≤ b^p := by unfold p;rw [pow_mul];exact Nat.pow_le_pow_left hu _
  have hw : L ≤ b^p := (show L ≤ L+2 by omega).trans ((Nat.le_self_pow (by decide) _).trans hv)
  change H ≤ L+(L+2)^6 at hH
  have he : H ≤ b^(p+1) := by
    rw [pow_succ]
    exact (show H ≤ b^p*2 by omega).trans (Nat.mul_le_mul_left _ (by omega))
  refine ⟨show L+2*H+6 ≤ 2^b by omega,?_⟩
  rw [pow_add,pow_mul b (4*k) 4,pow_mul b 4 k,pow_mul b (p+1) 2]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left he _)

set_option exponentiation.threshold 1200 in
/-- On a fixed bounded set of slopes the two algebraic speeds
cannot give an exponentially accurate exponential period. -/
theorem speed_bound (D : Curve) (K : ℝ) :
    ∃ e : ℕ, ∀ᶠ b : ℕ in atTop, ∀ {α β : ℂ},
      ‖α‖ ≤ K → ‖β‖ ≤ K → (α ≠ 0 ∨ β ≠ 0) →
      Bounded (D.w*α) b b → Bounded (D.w*β) b b →
      Real.exp (-((b:ℝ)^e)) < ‖α+β*D.tau-turn‖ := by
  classical
  obtain ⟨u⟩ := D.exists_center
  obtain ⟨k,hk⟩ : ∃ k : ℕ, 1100 ≤ k := ⟨1100,le_rfl⟩
  let t := k*9
  obtain ⟨e,he⟩ := polynomial_cost k t
  obtain ⟨q,hq⟩ := eventually_atTop.mp ((slope_disk D u K).and (polynomial_lower D))
  refine ⟨e,?_⟩
  filter_upwards [norm_auxiliary D u,he,eventually_ge_atTop q,eventually_ge_atTop 2]
    with b haux hcost hb hb' α β hα hβ hn ha hd
  by_contra! herr
  let m := b^4
  have hi : b ≤ m := Nat.le_self_pow (by decide) _
  obtain ⟨hupper,hlower⟩ := hq m (hb.trans hi)
  let n := m^k
  let L := Parameters.degree t m
  let J := Parameters.order t m
  obtain ⟨h₁,h₂,h₃⟩ := Parameters.kernel_room t (hb'.trans hi)
  have hm : 0 < m := lt_of_lt_of_le (by decide : 0 < 2) (hb'.trans hi)
  have h₄ : L+1 ≤ J := (Nat.le_mul_of_pos_right _ (pow_pos hm t)).trans h₁
  have h₅ : J ≤ L+(L+2)^6 := calc
    _ ≤ 6*m*J := Nat.le_mul_of_pos_left _ (by positivity)
    _ ≤ L^2 := h₂.le
    _ ≤ (L+2)^6 := (Nat.pow_le_pow_left (show L ≤ L+2 by omega) _).trans
      (Nat.pow_le_pow_right (by omega) (by decide))
    _ ≤ _ := Nat.le_add_left _ _
  obtain ⟨c,hc,hc',hvan,hq'⟩ := haux ha hd h₄ (hcost J h₅).1 h₃
  obtain ⟨j,hj,hj'⟩ := nonzero_jet u hn c hc
  have hp : ∃ j, ∃ s, coefficient (ray D c u.z α β s) j ≠ 0 := ⟨j,hj'⟩
  let H := Nat.find hp
  have hH : ∃ s, coefficient (ray D c u.z α β s) H ≠ 0 := Nat.find_spec hp
  have hjH : J ≤ H := by
    by_contra! hv
    obtain ⟨s,hs⟩ := hH
    exact hs (hvan s H hv)
  have hz (s : ℂ) (j : ℕ) (hj : j < H) : coefficient (ray D c u.z α β s) j = 0 :=
    not_ne_iff.mp (fun h => Nat.find_min hp hj ⟨s,h⟩)
  obtain ⟨hroom,herr'⟩ := hcost H ((Nat.find_min' hp hj').trans hj)
  obtain ⟨p,hp,hsize,hpoly⟩ := hq' H hjH (hroom.trans (Nat.pow_le_pow_right (by decide) hi)) hH
  have hs₁ : (b:ℝ)^16 = (m:ℝ)^4 := by rw [show (m:ℝ) = (b:ℝ)^4 by simp [m],←pow_mul]
  have hs₂ : (b:ℝ)^8 = (m:ℝ)^2 := by rw [show (m:ℝ) = (b:ℝ)^4 by simp [m],←pow_mul]
  rw [hs₁] at hsize hpoly
  rw [hs₂] at hc'
  have hn' : m^1100 ≤ n := Nat.pow_le_pow_right hm hk
  obtain ⟨s,hs,hs',hl⟩ := hlower hn' (lt_of_lt_of_le (Nat.zero_lt_succ L) (h₄.trans hjH)) hp hsize
  have hbnd (i j k) : ‖(c i j k:ℂ)‖ ≤ Real.exp ((H:ℝ)*(m:ℝ)^2) :=
    (hc' i j k).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hjH) (sq_nonneg _)))
  have hn₁ : m^8 ≤ n := Nat.pow_le_pow_right hm ((by decide : 8 ≤ 1100).trans hk)
  have hn₂ : (L+1)*n^9 ≤ H := by rw [show n^9 = m^t by unfold n t;rw [pow_mul]];exact h₁.trans hjH
  have hrate : ‖α+β*D.tau-turn‖ ≤ Real.exp (-((n:ℝ)^4*(H:ℝ)^2)) := by
    refine herr.trans (Real.exp_le_exp.mpr (neg_le_neg ?_))
    exact_mod_cast herr'
  have hu := hupper c hα hβ hn₁ hn₂ hbnd hrate hz s hs
  exact hl.not_ge ((hpoly s (by simpa only [m,Nat.cast_pow] using hs')).trans
    (mul_le_mul_of_nonneg_right hu (Real.exp_pos _).le))

end
end ZilberPink.Schneider.ExpPeriod.Vector

namespace ZilberPink.Schneider.ExpPeriod.Vector

open Filter RatioLog Precision
noncomputable section

theorem bounded_pos {v : ℂ} {k : ℕ} (hv : RatioLog.Bounded v k k) : 0 < k := by
  obtain ⟨K,hK,_,_,h,_⟩ := hv
  letI := hK
  exact Module.finrank_pos.trans_le h

theorem bounded_speed {k : ℕ} {v : ℂ} (hv : RatioLog.Bounded v k k) {a : ℤ} (ha : |a| ≤ 2^k) :
    RatioLog.Bounded ((a:ℂ)/v) (6*k^2) (6*k^2) := by
  have hk := bounded_pos hv
  obtain ⟨K,hK,u,hu,hd,h⟩ := hv
  letI := hK
  have hi := height_div (HeightLE.iff_mulHeight.mpr (Sized.int (K:=K) ha).height) (height_scaled h)
  have he := bounded_height hi hd
  change RatioLog.Bounded ((a:ℂ)/(u:ℂ)) k _ at he
  rw [hu,show 2*((k+2*k)*k) = 6*k^2 by ring] at he
  exact he.mono (by nlinarith) le_rfl

private theorem coordinates {τ : ℂ} (ht : 0 < τ.im) :
    ∃ B : ℝ, 0 < B ∧ ∀ a c : ℤ, max ‖(a:ℂ)‖ ‖(c:ℂ)‖ ≤ B*‖(a:ℂ)-c*τ‖ := by
  refine ⟨1+τ.im⁻¹*(1+‖τ‖),by positivity,fun a c => ?_⟩
  let z := (a:ℂ)-c*τ
  have hc : ‖(c:ℂ)‖ ≤ τ.im⁻¹*‖z‖ := by
    rw [inv_mul_eq_div,le_div_iff₀ ht,Complex.norm_intCast]
    have h := Complex.abs_im_le_norm z
    simpa only [z,Complex.sub_im,Complex.mul_im,Complex.intCast_re,Complex.intCast_im,
      zero_mul,add_zero,zero_sub,abs_neg,abs_mul,abs_of_pos ht] using h
  have ha : ‖(a:ℂ)‖ ≤ ‖z‖+τ.im⁻¹*‖z‖*‖τ‖ := calc
    _ = ‖z+(c:ℂ)*τ‖ := by rw [show z+c*τ = a from sub_add_cancel ..]
    _ ≤ ‖z‖+‖(c:ℂ)‖*‖τ‖ := by rw [←norm_mul];exact norm_add_le _ _
    _ ≤ _ := by gcongr
  rw [show (1+τ.im⁻¹*(1+‖τ‖))*‖(a:ℂ)-c*τ‖ = ‖z‖+τ.im⁻¹*‖z‖*‖τ‖ + τ.im⁻¹*‖z‖ by unfold z;ring]
  exact max_le (ha.trans (le_add_of_nonneg_right (by positivity)))
    (hc.trans (le_add_of_nonneg_left (by positivity)))

/-- Bounded geometric speeds suffice even when the lattice coefficients
are exponentially large. The integral lattice has a positive gap at zero. -/
theorem near_period (D : Curve) :
    ∃ (K : ℝ) (t : ℕ), ∀ (v : ℂ) (a c : ℤ), (a ≠ 0 ∨ c ≠ 0) →
    let γ := ((a:ℂ)-c*D.tau)/(D.w*turn)
    ‖v-γ‖ ≤ (b t)⁻¹ →
    ∃ α β : ℂ, ‖α‖ ≤ K ∧ ‖β‖ ≤ K ∧ (α ≠ 0 ∨ β ≠ 0) ∧
      D.w*α = (a:ℂ)/v ∧ D.w*β = ((-c:ℤ):ℂ)/v ∧
      ‖α+β*D.tau-turn‖ ≤ b t * ‖v-γ‖ := by
  have ht : 0 < D.tau.im := D.positive
  obtain ⟨B,hB,hbound⟩ := coordinates ht
  let δ := min 1 D.tau.im / (2*‖D.w*turn‖)
  have hd : 0 < δ := div_pos (lt_min zero_lt_one ht)
    (mul_pos (by norm_num) (norm_pos_iff.mpr (mul_ne_zero D.hw turn_ne)))
  obtain ⟨t,h⟩ := (power_large (max δ⁻¹ (‖turn‖/δ)) 0).exists
  rw [pow_zero,mul_one] at h
  have hi : (b t)⁻¹ ≤ δ := ((inv_lt_comm₀ (b_pos _) hd).mpr ((le_max_left ..).trans_lt h)).le
  have hr : ‖turn‖/δ ≤ b t := (le_max_right ..).trans h.le
  refine ⟨2*B*‖turn‖,t,fun v a c hn => ?_⟩
  let z := (a:ℂ)-c*D.tau
  let γ := z/(D.w*turn)
  change ‖v-γ‖ ≤ _ → _
  intro herr
  have hgap : 2*δ ≤ ‖γ‖ := by
    rw [show ‖γ‖ = ‖z‖/‖D.w*turn‖ from norm_div ..,show 2*δ = min 1 D.tau.im / ‖D.w*turn‖ by unfold δ;ring]
    exact div_le_div_of_nonneg_right (factor_gap ht a c hn) (norm_nonneg _)
  have hv₀ : δ ≤ ‖v‖ := by
    have h := norm_sub_norm_le γ v
    rw [norm_sub_rev] at h
    linarith only [hi,herr,h,hgap]
  have hv : v ≠ 0 := norm_pos_iff.mp (hd.trans_le hv₀)
  have hγ : ‖γ‖ ≤ 2*‖v‖ := by
    have h := norm_sub_norm_le γ v
    rw [norm_sub_rev] at h
    linarith only [hi,herr,h,hv₀]
  have hz : ‖z‖ = ‖γ‖*‖D.w‖*‖turn‖ := by
    rw [mul_assoc,←norm_mul,←norm_mul,show γ*(D.w*turn) = z from div_mul_cancel₀ _ (mul_ne_zero D.hw turn_ne)]
  have hspeed (x : ℂ) (hx : ‖x‖ ≤ max ‖(a:ℂ)‖ ‖(c:ℂ)‖) : ‖x/(D.w*v)‖ ≤ 2*B*‖turn‖ := by
    rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr (mul_ne_zero D.hw hv)),norm_mul]
    refine (hx.trans (hbound a c)).trans ?_
    change B*‖z‖ ≤ _
    rw [hz,show 2*B*‖turn‖*(‖D.w‖*‖v‖) = B*((2*‖v‖)*‖D.w‖*‖turn‖) by ring]
    gcongr
  let α := (a:ℂ)/(D.w*v)
  let β := -(c:ℂ)/(D.w*v)
  have hp : α ≠ 0 ∨ β ≠ 0 := by
    rcases hn with hn | hn
    · exact .inl (div_ne_zero (Int.cast_ne_zero.mpr hn) (mul_ne_zero D.hw hv))
    exact .inr (div_ne_zero (neg_ne_zero.mpr (Int.cast_ne_zero.mpr hn)) (mul_ne_zero D.hw hv))
  refine ⟨α,β,hspeed _ (le_max_left ..),hspeed _ (by rw [norm_neg];exact le_max_right ..),hp,
    by unfold α;field_simp [D.hw],by unfold β;rw [Int.cast_neg];field_simp [D.hw],?_⟩
  have he : α+β*D.tau-turn = (turn/v)*(γ-v) := by
    unfold α β γ z
    field_simp [D.hw,turn_ne]
    ring
  rw [he,norm_mul,norm_div,norm_sub_rev γ v]
  exact mul_le_mul_of_nonneg_right ((div_le_div_of_nonneg_left (norm_nonneg _) hd hv₀).trans hr) (norm_nonneg _)

end
end ZilberPink.Schneider.ExpPeriod.Vector

/-!
# A uniform separation estimate for a variable period

The curve, including its scaling, is fixed. The field of the
approximant and the two integer coefficients of the chosen
nonzero period may all vary. The degree and the logarithms
of the denominator, conjugates and lattice coefficients
enter polynomially.
-/

namespace ZilberPink.Schneider.ExpPeriod.Vector

open Filter RatioLog
noncomputable section

private theorem binary_exp (r : ℕ) : (b (2*r))⁻¹ ≤ Real.exp (-(r:ℝ)) := by
  rw [Real.exp_neg]
  apply inv_anti₀ (Real.exp_pos _)
  rw [b,←Real.exp_log (by norm_num : (0:ℝ)<2),←Real.exp_nat_mul,Real.exp_le_exp,Nat.cast_mul,Nat.cast_ofNat]
  have h : 1 ≤ 2*Real.log 2 := by linarith [Real.log_two_gt_d9]
  nlinarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) r)]

theorem period_bound (D : Curve) :
    ∃ C e : ℕ, ∀ k v, Bounded v k k → ∀ (a c : ℤ), |a| ≤ 2^k → |c| ≤ 2^k →
      (a ≠ 0 ∨ c ≠ 0) → (b (C*k^e))⁻¹ < ‖v-((a:ℂ)-c*D.tau)/(D.w*turn)‖ := by
  obtain ⟨K,t,ht⟩ := near_period D
  obtain ⟨e,he⟩ := speed_bound D K
  obtain ⟨N,hN⟩ := eventually_atTop.mp he
  refine ⟨t+2*(6+N)^e,2*e,fun k v hv a c ha hc hh => ?_⟩
  have hk := bounded_pos hv
  let m := (6+N)*k^2
  have hm : 6*k^2 ≤ m := Nat.mul_le_mul_right _ (Nat.le_add_right ..)
  have hm' : N ≤ m := (Nat.le_add_left N 6).trans (Nat.le_mul_of_pos_right _ (pow_pos hk 2))
  have hcost : t+2*m^e ≤ (t+2*(6+N)^e)*k^(2*e) := by
    unfold m
    rw [mul_pow,add_mul,pow_mul,mul_assoc]
    exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (by positivity)) _
  have herr₀ := inv_anti₀ (b_pos _) (b_mono hcost)
  by_contra! herr
  have hgap := herr.trans herr₀
  obtain ⟨α,β,hα,hβ,hn,ha',hc',hg⟩ := ht v a c hh
    (hgap.trans (inv_anti₀ (b_pos _) (b_mono (Nat.le_add_right ..))))
  have h₁ : Bounded (D.w*α) m m := by rw [ha'];exact (bounded_speed hv ha).mono hm hm
  have h₂ : Bounded (D.w*β) m m := by rw [hc'];exact (bounded_speed hv (by rwa [abs_neg])).mono hm hm
  apply (hN m hm' hα hβ hn h₁ h₂).not_ge
  refine (hg.trans (mul_le_mul_of_nonneg_left hgap (b_pos t).le)).trans ?_
  rw [b_add,mul_inv,←mul_assoc,mul_inv_cancel₀ (b_pos _).ne',one_mul,←Nat.cast_pow]
  exact binary_exp _

end
end ZilberPink.Schneider.ExpPeriod.Vector

namespace ZilberPink.Schneider.ExpPeriod

open Legendre Legendre.CM RatioLog Coordinates.UpperCharts
noncomputable section

theorem power_transfer (f : ℤ → ℤ → ℂ) {C e : ℕ}
    (h : ∀ k β, Bounded β k k → ∀ (a c : ℤ), |a| ≤ 2^k → |c| ≤ 2^k → (a ≠ 0 ∨ c ≠ 0) →
      (b (C*k^e))⁻¹ < ‖β - f a c‖) :
    ∃ C' : ℕ, ∀ k β, Bounded β k k → ∀ (a c : ℤ), |a| ≤ 2^k → |c| ≤ 2^k → (a ≠ 0 ∨ c ≠ 0) →
      (b (C'*k^(2*e)))⁻¹ < ‖β - (2*f a c)^12‖ := by
  obtain ⟨M,hM⟩ := normalized_roots (τ:=0) isAlgebraic_zero
  refine ⟨C*(M+1)^e*12,fun k β hβ a c ha hc hn => ?_⟩
  let t := (M+1)*k^2
  have hi : M*k^2 ≤ t := Nat.mul_le_mul_right _ (Nat.le_succ M)
  have hk : k ≤ t := (Nat.le_self_pow (by decide) k).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos M))
  have hb : (2:ℤ)^k ≤ 2^t := pow_le_pow_right₀ (by norm_num) hk
  have hp : 0 < (b (C*t^e))⁻¹ := inv_pos.mpr (b_pos _)
  have he : ((b (C*t^e))⁻¹)^12 ≤ ‖β/2^12 - (f a c)^12‖ := by
    refine power_separation (by decide) hp.le ?_
    intro α hα
    have hs := hM k β hβ 1 0 (by simpa using (one_le_pow₀ (by norm_num : (1:ℤ)≤2) (n:=k)))
      (by simp) α (by simpa using hα)
    exact (h t α (hs.mono hi hi) a c (ha.trans hb) (hc.trans hb) hn).le
  have hu : C*(M+1)^e*12*k^(2*e) = (C*t^e)*12 := by
    unfold t
    rw [mul_pow,←pow_mul]
    ring
  rw [hu,b_mul,←inv_pow,show β - (2*f a c)^12 = 2^12*(β/2^12-(f a c)^12) by ring,norm_mul]
  exact he.trans_lt (lt_mul_of_one_lt_left ((pow_pos hp _).trans_le he) (by norm_num))

theorem scale_identity {τ w : ℂ} (hp : 0 < τ.im) (hs : w^12 = ((Real.pi:ℂ)^12 * Node.disc τ)⁻¹) (z : ℂ) :
    (2*(z/(w*turn)))^12 = z^12 * Node.disc τ := by
  have hI : Complex.I^12 = 1 := by
    rw [show 12=2*6 by decide,pow_mul,Complex.I_sq]
    norm_num
  have hπ : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hd := Node.disc_ne hp
  rw [turn,mul_pow,div_pow,mul_pow,mul_pow,mul_pow,hI,hs]
  field_simp

/-- Approximation of a modular discriminant at a fixed period with
algebraic j-invariant. The integral coefficients may grow
exponentially in the budget for the algebraic approximant. -/
theorem algebraic_discriminant_bound {τ : ℂ} (hp : 0 < τ.im) (hj : IsAlgebraic ℚ (Delta.J τ+768)) :
    ∃ C e : ℕ, ∀ k β, Bounded β k k → ∀ (a c : ℤ), |a| ≤ 2^k → |c| ≤ 2^k → (a ≠ 0 ∨ c ≠ 0) →
      (b (C*k^e))⁻¹ < ‖β-((a:ℂ)-c*τ)^12 * Node.disc τ‖ := by
  by_cases hq : QuadraticSlope τ
  · obtain ⟨C,hC⟩ := discriminant_bound hp ⟨τ,⟨hp,hq⟩,rfl⟩
    exact ⟨C,432,hC⟩
  obtain ⟨L,w,hl,ht,hw,hs,hg,hh⟩ := normalized_lattice τ hp hj
  let D : Curve := ⟨L,w,hl,ht.symm ▸ hp,ht.symm ▸ hq,hw,hg,hh⟩
  obtain ⟨C,e,hC⟩ := Vector.period_bound D
  rw [show D.tau=τ from ht] at hC
  obtain ⟨M,hM⟩ := power_transfer (fun a c => ((a:ℂ)-c*τ)/(w*turn)) hC
  simp only [scale_identity hp hs] at hM
  exact ⟨M,2*e,hM⟩

end
end ZilberPink.Schneider.ExpPeriod
