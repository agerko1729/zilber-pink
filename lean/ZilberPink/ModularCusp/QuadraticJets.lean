import ZilberPink.BoundaryMatch.AlgebraicRates
import ZilberPink.BoundaryMatch.CuspRatios
import ZilberPink.ModularCusp.Periods
import ZilberPink.ModularCusp.Germs

/-!
# Three simultaneous poles with two torsion power ratios
-/

/-!
## Errors below every exponential bound in the bit length

Rational expressions of bounded algebraic bit length have exponential
size. The same bound for the reciprocal forces a sufficiently small
expression to vanish.
-/

namespace ZilberPink.Legendre.CM.TripleCusp
open Filter Topology RatioLog PoleLimits
noncomputable section

variable {I : Type}

def Scale (F : Filter I) (b : I → ℕ) (f : I → ℂ) : Prop :=
  ∃ n : ℕ, ∀ᶠ i in F, ‖f i‖ ≤ (2 : ℝ) ^ (n * (b i + 1))

def Tiny (F : Filter I) (b : I → ℕ) (f : I → ℂ) : Prop :=
  ∀ n : ℕ, Tendsto (fun i => (2 : ℝ) ^ (n * (b i + 1)) * ‖f i‖) F (𝓝 0)

variable {F : Filter I} {b : I → ℕ} {f g : I → ℂ}

namespace Scale

theorem bits (hf : BitBound f b) : Scale F b f := by
  obtain ⟨d,n,h⟩ := hf
  refine ⟨n, .of_forall fun i => ?_⟩
  obtain ⟨K,_,z,hz,_,a,ha,_,hs⟩ := h i
  have he := hs.bound K.val.toRingHom
  rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast] at he
  change (a : ℝ) * ‖(z : ℂ)‖ ≤ _ at he
  have h₁ : (1 : ℝ) ≤ a := by exact_mod_cast ha
  rw [hz] at he
  exact (le_mul_of_one_le_left (norm_nonneg _) h₁).trans he

theorem const (c : ℂ) : Scale F b (fun _ => c) := by
  obtain ⟨n,hn⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).eventually
    (eventually_ge_atTop ‖c‖)).exists
  exact ⟨n, .of_forall fun i => hn.trans (pow_le_pow_right₀ (by norm_num)
    (Nat.le_mul_of_pos_right _ (by omega)))⟩

theorem mono (hf : Scale F b f) (he : ∀ᶠ i in F, ‖g i‖ ≤ ‖f i‖) : Scale F b g := by
  obtain ⟨n,hn⟩ := hf
  exact ⟨n, (he.and hn).mono fun _ h => h.1.trans h.2⟩

theorem add (hf : Scale F b f) (hg : Scale F b g) : Scale F b (fun i => f i + g i) := by
  obtain ⟨n,hn⟩ := hf
  obtain ⟨m,hm⟩ := hg
  refine ⟨n+m+1, ?_⟩
  filter_upwards [hn,hm] with i hi hj
  have hc (k : ℕ) (hk : k ≤ n+m) :
      (2:ℝ)^(k*(b i+1)) ≤ 2^((n+m)*(b i+1)) :=
    pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ hk)
  calc
    _ ≤ ‖f i‖ + ‖g i‖ := norm_add_le _ _
    _ ≤ 2^((n+m)*(b i+1)) * 2 := by
      linarith only [hi, hj, hc n (by omega), hc m (by omega)]
    _ ≤ _ := by
      rw [← pow_succ]
      apply pow_le_pow_right₀ (by norm_num)
      rw [add_mul (n+m), one_mul]
      omega

theorem sub (hf : Scale F b f) (hg : Scale F b g) : Scale F b (fun i => f i - g i) := by
  have hn : Scale F b (fun i => -g i) := hg.mono (.of_forall fun _ => (norm_neg _).le)
  simpa only [sub_eq_add_neg] using hf.add hn

theorem mul (hf : Scale F b f) (hg : Scale F b g) : Scale F b (fun i => f i * g i) := by
  obtain ⟨n,hn⟩ := hf
  obtain ⟨m,hm⟩ := hg
  refine ⟨n+m, ?_⟩
  filter_upwards [hn,hm] with i hi hj
  rw [norm_mul, add_mul, pow_add]
  exact mul_le_mul hi hj (norm_nonneg _) (by positivity)

end Scale

namespace Tiny

theorem limit (hf : Tiny F b f) : Tendsto f F (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa using hf 0

theorem mono (hf : Tiny F b f) (he : ∀ᶠ i in F, ‖g i‖ ≤ ‖f i‖) : Tiny F b g := by
  intro n
  exact squeeze_zero' (.of_forall fun i => by positivity)
    (he.mono fun _ h => mul_le_mul_of_nonneg_left h (by positivity)) (hf n)

theorem congr (hf : Tiny F b f) (he : f =ᶠ[F] g) : Tiny F b g :=
  hf.mono (he.mono fun _ h => (congrArg norm h).ge)

theorem add (hf : Tiny F b f) (hg : Tiny F b g) : Tiny F b (fun i => f i + g i) := by
  intro n
  have h := (hf n).add (hg n)
  simp only [← mul_add, add_zero] at h
  exact squeeze_zero' (.of_forall fun i => by positivity)
    (.of_forall fun _ => mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)) h

theorem sub (hf : Tiny F b f) (hg : Tiny F b g) : Tiny F b (fun i => f i - g i) := by
  have hn : Tiny F b (fun i => -g i) := hg.mono (.of_forall fun _ => (norm_neg _).le)
  simpa only [sub_eq_add_neg] using hf.add hn

theorem mul (hf : Tiny F b f) (hg : Scale F b g) : Tiny F b (fun i => f i * g i) := by
  obtain ⟨m,hm⟩ := hg
  intro n
  refine squeeze_zero' (.of_forall fun i => by positivity) ?_ (hf (n+m))
  filter_upwards [hm] with i hi
  rw [norm_mul, add_mul, pow_add, mul_assoc, mul_comm _ ‖f i‖]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hi (norm_nonneg _)) (by positivity)

theorem vanish (hf : Tiny F b f) (hg : BitBound f b) : ∀ᶠ i in F, f i = 0 := by
  have hh := (hf.mul (Scale.bits ((BitBound.const isAlgebraic_one).div hg))).limit
  filter_upwards [hh.eventually (eventually_ne_nhds (show (0:ℂ) ≠ 1 from zero_ne_one))] with i hi
  by_contra hn
  exact hi (by simp [hn])

theorem of_rapid {a : I → ℝ} {L : ℝ} (h : Rapid F a (fun i => ‖f i‖))
    (hb : ∀ᶠ i in F, (b i : ℝ) + 1 ≤ L * a i) : Tiny F b f := by
  intro n
  refine squeeze_zero' (.of_forall fun i => by positivity) ?_ (h (n * Real.log 2 * L) 1)
  filter_upwards [hb] with i hi
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have he (k : ℕ) : (2:ℝ)^k = Real.exp (k * Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  rw [he, Real.exp_le_exp, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_one]
  have hx := mul_le_mul_of_nonneg_left hi (show 0 ≤ (n:ℝ) * Real.log 2 by positivity)
  linarith only [hx]

end Tiny

end
end ZilberPink.Legendre.CM.TripleCusp

/-!
## Quadratic data at a sequence of poles

All coefficients are real algebraic numbers of bounded degree,
with logarithmic size linear in the integer bit bound.
-/

namespace ZilberPink.Legendre.CM.TripleCusp
open Filter Topology Coordinates.UpperCharts RatioLog
noncomputable section
variable {I : Type} {F : Filter I} {b : I → ℕ} {w p A : I → ℂ} {κ : ℂ}

structure PoleData (F : Filter I) (b : I → ℕ) (w A : I → ℂ) (κ : ℂ) where
  B : I → ℂ
  C : I → ℂ
  H : I → ℂ
  b_bits : BitBound B b
  c_bits : BitBound C b
  h_bits : BitBound H b
  b_im : ∀ i, (B i).im = 0
  c_im : ∀ i, (C i).im = 0
  h_im : ∀ i, (H i).im = 0
  eqn : ∀ᶠ i in F, A i * (w i + H i) = κ * monic (B i) (C i) (w i)
  scale : Scale F b w

theorem data_of_lift {P : I → MatZ} {N : I → ℕ} {m n : ℕ} {s : ℤ}
    (hm : 0 < m) (hk : κ ≠ 0)
    (hP : ∀ i j a, |P i j a| ≤ 2^(b i)) (hN : ∀ i, N i ≤ 2^(b i))
    (he : ∀ᶠ i in F, Lift (w i) (p i) (N i) (P i) ∧
      A i = κ * delta m n s (w i) (p i) ∧ A i ≠ 0) (ha : Tiny F b A) :
    Nonempty (PoleData F b w A κ) := by
  have z (j a : Fin 2) := BitBound.int (fun i => P i j a) (fun i => hP i j a)
  have r (t : ℕ) : BitBound (fun _ => (t:ℂ)) b :=
    BitBound.const (by simpa using isAlgebraic_algebraMap (A := ℂ) (t:ℚ))
  have zs : BitBound (fun _ => (s:ℂ)) b :=
    BitBound.const (by simpa using isAlgebraic_algebraMap (A := ℂ) (s:ℚ))
  let B := fun i => linearCoeff m n s (P i)
  let C := fun i => constCoeff m n s (P i)
  let H := fun i => offset (P i)
  have hH : BitBound H b := (z 1 1).div (z 1 0)
  have hB : BitBound B b := hH.sub (((((r n).mul (z 0 0)).div (z 1 0)).add zs).div (r m))
  have hC : BitBound C b := (BitBound.const isAlgebraic_zero).sub
    (((((r n).mul (z 0 1)).div (z 1 0)).add (zs.mul hH)).div (r m))
  have hs : Scale F b (fun i => (N i:ℂ)) := Scale.bits (BitBound.nat N hN)
  have hd := ((ha.mul (Scale.const κ⁻¹)).mul (hs.mul (Scale.const (m:ℂ)))).limit
  have hE : ∀ᶠ i in F, P i 1 0 ≠ 0 := by
    filter_upwards [he,(tendsto_zero_iff_norm_tendsto_zero.mp hd).eventually
      (gt_mem_nhds zero_lt_one)] with i h v
    have eg : A i * κ⁻¹ = delta m n s (w i) (p i) := by rw [h.2.1]; field_simp
    rw [eg] at v
    exact h.1.pole_ne hm (eg ▸ mul_ne_zero h.2.2 (inv_ne_zero hk)) v
  have hsum : Scale F b (fun i => w i + H i) := hs.mono (by
    filter_upwards [he,hE] with i h v
    exact h.1.pole_le v)
  have hw : Scale F b w := by simpa only [add_sub_cancel_right] using hsum.sub (Scale.bits hH)
  refine ⟨⟨B,C,H,hB,hC,hH,fun i => linearCoeff_im _,fun i => constCoeff_im _,
    fun i => offset_im _,?_,hw⟩⟩
  filter_upwards [he,hE] with i h v
  rw [h.2.1,mul_assoc]
  exact congrArg (κ * ·) (h.1.monic_eq hm v).symm

theorem PoleData.small (X : PoleData F b w A κ) (hk : κ ≠ 0) (ha : Tiny F b A) :
    Tiny F b (fun i => monic (X.B i) (X.C i) (w i)) := by
  apply ((ha.mul (X.scale.add (Scale.bits X.h_bits))).mul (Scale.const κ⁻¹)).congr
  filter_upwards [X.eqn] with i h
  rw [h]
  field_simp

end
end ZilberPink.Legendre.CM.TripleCusp

/-!
## Coincidence of the two quadratics

Above height one a real affine polynomial with small value must
have small slope. Apply algebraic separation to the difference
of the monic quadratics, first to its slope and then to its constant.
-/

namespace ZilberPink.Legendre.CM.TripleCusp.PoleData
open Filter Topology RatioLog
noncomputable section
variable {I : Type} {F : Filter I} {b : I → ℕ} {w A D : I → ℂ} {κ : ℂ}

private theorem slope_le {a c z : ℂ} (ha : a.im = 0) (hc : c.im = 0)
    (hz : 1 ≤ z.im) : ‖a‖ ≤ ‖a*z+c‖ := by
  have h : a = (a.re:ℂ) := Complex.ext rfl ha
  have he : ‖a‖ = |a.re| := by conv_lhs => rw [h,Complex.norm_real,Real.norm_eq_abs]
  calc
    _ ≤ |(a*z+c).im| := by
      rw [he,Complex.add_im,Complex.mul_im,ha,hc,zero_mul,add_zero,add_zero,
        abs_mul,abs_of_nonneg (zero_le_one.trans hz)]
      exact le_mul_of_one_le_right (abs_nonneg _) hz
    _ ≤ _ := Complex.abs_im_le_norm _

theorem coincide (X : PoleData F b w A κ) (Y : PoleData F b w D κ)
    (hk : κ ≠ 0) (hw : ∀ᶠ i in F, 1 ≤ (w i).im) (hA : Tiny F b A) (hD : Tiny F b D) :
    ∀ᶠ i in F, X.B i = Y.B i ∧ X.C i = Y.C i := by
  have h : Tiny F b (fun i => (X.B i-Y.B i)*w i + (X.C i-Y.C i)) := by
    apply ((X.small hk hA).sub (Y.small hk hD)).congr
    exact .of_forall fun i => by unfold monic; ring
  have hv : Tiny F b (fun i => X.B i-Y.B i) := h.mono (hw.mono fun i hi =>
    slope_le (by simp [X.b_im,Y.b_im]) (by simp [X.c_im,Y.c_im]) hi)
  have hz := hv.vanish (X.b_bits.sub Y.b_bits)
  have hu : Tiny F b (fun i => X.C i-Y.C i) :=
    h.congr (hz.mono fun i hi => by simp only [hi,zero_mul,zero_add])
  filter_upwards [hz,hu.vanish (X.c_bits.sub Y.c_bits)] with i h₁ h₂
  exact ⟨sub_eq_zero.mp h₁,sub_eq_zero.mp h₂⟩

theorem den_ne (X : PoleData F b w A κ) (hw : ∀ᶠ i in F, 1 ≤ (w i).im) :
    ∀ᶠ i in F, w i + X.H i ≠ 0 := by
  filter_upwards [hw] with i hi hn
  have ht := congrArg Complex.im hn
  simp only [Complex.add_im,X.h_im,add_zero,Complex.zero_im] at ht
  linarith

theorem ratio (X : PoleData F b w A κ) (Y : PoleData F b w D κ)
    (hk : κ ≠ 0) (hw : ∀ᶠ i in F, 1 ≤ (w i).im) (hn : ∀ᶠ i in F, A i ≠ 0)
    (hA : Tiny F b A) (hD : Tiny F b D) :
    ∀ᶠ i in F, D i / A i * (w i + Y.H i) = w i + X.H i := by
  filter_upwards [X.coincide Y hk hw hA hD,hn,X.eqn,Y.eqn] with i hi hv hx hy
  rw [hi.1,hi.2] at hx
  rw [div_mul_eq_mul_div,hy,←hx,mul_div_cancel_left₀ _ hv]

end
end ZilberPink.Legendre.CM.TripleCusp.PoleData

/-!
## Recovering an exact quadratic root from a limiting ratio

The two displacements have a common quadratic numerator. Their
ratio is the quotient of two linear denominators. The error in
this ratio controls the distance to a point of bounded algebraic
degree and linear bit cost. Separation gives an exact root there.
-/

namespace ZilberPink.Legendre.CM.TripleCusp.PoleData
open Filter Topology RatioLog
noncomputable section
variable {I : Type} {F : Filter I} {b : I → ℕ} {w A D R : I → ℂ} {κ c : ℂ}

theorem ratio_one (X : PoleData F b w A κ) (Y : PoleData F b w D κ)
    (hw : ∀ᶠ i in F, 1 ≤ (w i).im)
    (h : ∀ᶠ i in F, R i * (w i + Y.H i) = w i + X.H i)
    (he : Tiny F b (fun i => R i - 1)) : ∀ᶠ i in F, R i = 1 := by
  have hg : Tiny F b (fun i => X.H i - Y.H i) := by
    apply (he.mul (X.scale.add (Scale.bits Y.h_bits))).congr
    filter_upwards [h] with i hi
    linear_combination hi
  filter_upwards [h,hg.vanish (X.h_bits.sub Y.h_bits),Y.den_ne hw] with i hi hz hn
  rw [sub_eq_zero.mp hz] at hi
  exact mul_right_cancel₀ hn (hi.trans (one_mul _).symm)

theorem exact_root (X : PoleData F b w A κ) (Y : PoleData F b w D κ)
    (hk : κ ≠ 0) (hc : IsAlgebraic ℚ c) (hn : c ≠ 1)
    (h : ∀ᶠ i in F, R i * (w i + Y.H i) = w i + X.H i)
    (ha : Tiny F b A) (he : Tiny F b (fun i => R i - c)) :
    ∃ z : I → ℂ, Scale F b z ∧ Tendsto (fun i => w i - z i) F (𝓝 0) ∧
      ∀ᶠ i in F, monic (X.B i) (X.C i) (z i) = 0 ∧
        (R i - c) * (w i + Y.H i) = (1-c) * (w i-z i) := by
  let z := fun i => (c * Y.H i - X.H i)/(1-c)
  have h₀ : 1-c ≠ 0 := sub_ne_zero.mpr hn.symm
  have hb : BitBound z b := (((BitBound.const hc).mul Y.h_bits).sub X.h_bits).div
    ((BitBound.const isAlgebraic_one).sub (BitBound.const hc))
  have hd : ∀ᶠ i in F, (R i - c) * (w i + Y.H i) = (1-c) * (w i-z i) := by
    filter_upwards [h] with i hi
    have hz : (1-c)*z i = c*Y.H i-X.H i := mul_div_cancel₀ _ h₀
    linear_combination hi + hz
  have hs : Tiny F b (fun i => w i-z i) := by
    apply ((he.mul (X.scale.add (Scale.bits Y.h_bits))).mul (Scale.const (1-c)⁻¹)).congr
    filter_upwards [hd] with i hi
    rw [hi]
    field_simp
  have hv : Tiny F b (fun i => monic (X.B i) (X.C i) (z i)) := by
    apply ((X.small hk ha).sub (hs.mul ((X.scale.add (Scale.bits hb)).add
      (Scale.bits X.b_bits)))).congr
    exact .of_forall fun i => by unfold monic; ring
  have hz := hv.vanish (((hb.pow 2).add (X.b_bits.mul hb)).add X.c_bits)
  exact ⟨z,Scale.bits hb,hs.limit,hz.and hd⟩

/-- Division by the first displacement cancels the near root.
The remaining factor has imaginary part tending to infinity. -/
theorem divided_difference {w z R A B C H G : ℂ}
    (hR : R*(w+G) = w+H) (hA : A*(w+H) = κ*monic B C w)
    (hz : monic B C z = 0) (hd : (R-c)*(w+G) = (1-c)*(w-z))
    (hn : w+G ≠ 0) (ha : A ≠ 0) :
    ((R-c)/A) * (w+z+B) * κ = (1-c)*R := by
  have hp : κ * ((w-z)*(w+z+B)) = A*(w+H) := by
    unfold monic at hz hA
    linear_combination -hA-κ*hz
  field_simp
  apply mul_right_cancel₀ hn
  linear_combination (w+z+B)*κ*hd + (1-c)*hp - (1-c)*A*hR

end
end ZilberPink.Legendre.CM.TripleCusp.PoleData

/-!
## Separation at two simultaneous rational cusps

A second order error estimate would force the ratio of the
two displacements to be negligible. The common numerator
formula makes this impossible above height one.
-/

namespace ZilberPink.Legendre.CM.TripleCusp
open Coordinates.UpperCharts Filter Topology
noncomputable section
variable {I : Type} {F : Filter I} {b : I → ℕ} {w z B A D : I → ℂ} {κ c : ℂ}

private theorem second_factor (hw : Tendsto (fun i => (w i).im) F atTop)
    (hz : Tendsto (fun i => w i-z i) F (𝓝 0)) (hb : ∀ i, (B i).im = 0) :
    Tendsto (fun i => ‖w i + z i + B i‖) F atTop := by
  refine tendsto_atTop_mono' F ?_ hw
  filter_upwards [hw.eventually (eventually_ge_atTop 1),
    (tendsto_zero_iff_norm_tendsto_zero.mp hz).eventually (gt_mem_nhds zero_lt_one)] with i hi hj
  have hv := Complex.im_le_norm (w i - z i)
  have hu := Complex.im_le_norm (w i + z i + B i)
  rw [Complex.sub_im] at hv
  rw [Complex.add_im,Complex.add_im,hb] at hu
  linarith

theorem PoleData.separate [F.NeBot] (X : PoleData F b w A κ) (Y : PoleData F b w D κ)
    (hk : κ ≠ 0) (hc : IsAlgebraic ℚ c) (hw : Tendsto (fun i => (w i).im) F atTop)
    (ha : ∀ᶠ i in F, A i ≠ 0) (he : ∀ᶠ i in F, A i ≠ D i)
    (hA : Tiny F b A) (hD : Tiny F b D) (hr : Tiny F b (fun i => D i / A i - c))
    (hj : Tendsto (fun i => (D i / A i - c) / A i) F (𝓝 0) →
      Tiny F b (fun i => (D i / A i - c) / A i)) : False := by
  let R := fun i => D i / A i
  let T := fun i => (R i - c) / A i
  have hw' := hw.eventually (eventually_ge_atTop 1)
  have hR : ∀ᶠ i in F, R i * (w i + Y.H i) = w i + X.H i :=
    X.ratio Y hk hw' ha hA hD
  by_cases h₁ : c = 1
  · subst c
    obtain ⟨i,hi,hn,hd⟩ := ((X.ratio_one Y hw' hR hr).and (ha.and he)).exists
    exact hd ((div_eq_one_iff_eq hn).mp hi).symm
  obtain ⟨z,hz,ht,heq⟩ := X.exact_root Y hk hc h₁ hR hA hr
  let L := fun i => w i + z i + X.B i
  have hL : Tendsto (fun i => ‖L i‖) F atTop := second_factor hw ht X.b_im
  have hT : ∀ᶠ i in F, T i * L i * κ = (1-c) * R i := by
    filter_upwards [hR,X.eqn,heq,Y.den_ne hw',ha] with i h₀ h₂ h₃ h₄ h₅
    exact PoleData.divided_difference h₀ h₂ h₃.1 h₃.2 h₄ h₅
  have hinv : Tendsto (fun i => (L i)⁻¹) F (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (by
      simpa only [Function.comp_def,norm_inv] using tendsto_inv_atTop_zero.comp hL)
  have hc' : Tendsto R F (𝓝 c) := by
    simpa only [sub_add_cancel,zero_add] using hr.limit.add_const c
  have hlim : Tendsto T F (𝓝 0) := by
    have hh := ((hc'.const_mul ((1-c)/κ)).mul hinv)
    rw [mul_zero] at hh
    apply hh.congr'
    filter_upwards [hT,hL.eventually (eventually_gt_atTop 0)] with i hi hv
    have hne := norm_pos_iff.mp hv
    field_simp
    linear_combination -hi
  have hs : Scale F b L := (X.scale.add hz).add (Scale.bits X.b_bits)
  have hr' : Tiny F b R := by
    have hh : Tiny F b T := hj hlim
    apply ((hh.mul hs).mul (Scale.const (κ/(1-c)))).congr
    filter_upwards [hT] with i hi
    have hn : 1-c ≠ 0 := sub_ne_zero.mpr (Ne.symm h₁)
    field_simp
    linear_combination hi
  have hz' := ((hr'.mul (X.scale.add (Scale.bits Y.h_bits))).congr hR).limit
  obtain ⟨i,hi,hd⟩ := (hw'.and ((tendsto_zero_iff_norm_tendsto_zero.mp hz').eventually
    (gt_mem_nhds zero_lt_one))).exists
  have h := Complex.im_le_norm (w i + X.H i)
  rw [Complex.add_im,X.h_im,add_zero] at h
  exact hd.not_ge (hi.trans h)

theorem quadratic_obstruction :
  ∀ (U : Ultrafilter ℕ) (b : ℕ → ℕ) (w p q : ℕ → ℂ) (M N : ℕ → ℕ) (P Q : ℕ → MatZ)
    (m n k l : ℕ) (s t : ℤ) (κ : ℂ) (A D : ℕ → ℂ) (c : ℂ),
    0 < m → 0 < n → 0 < k → 0 < l → κ ≠ 0 → IsAlgebraic ℚ c →
    (∀ i j a, |P i j a| ≤ 2^(b i)) → (∀ i j a, |Q i j a| ≤ 2^(b i)) →
    (∀ i, M i ≤ 2^(b i)) → (∀ i, N i ≤ 2^(b i)) →
    Tendsto (fun i => (w i).im) U atTop →
    (∀ᶠ i in (U : Filter ℕ),
      Lift (w i) (p i) (M i) (P i) ∧ Lift (w i) (q i) (N i) (Q i) ∧
      A i = κ * (w i - (n*p i+s)/m) ∧ D i = κ * (w i - (l*q i+t)/k) ∧
      A i ≠ 0 ∧ D i ≠ 0 ∧ A i ≠ D i) →
    Tiny U b A → Tiny U b D → Tiny U b (fun i => D i / A i - c) →
    (Tendsto (fun i => (D i / A i - c) / A i) U (𝓝 0) →
      Tiny U b (fun i => (D i / A i - c) / A i)) → False := by
  intro U b w p q M N P Q m n k l s t κ A D c hm _ hk _ hi hc hP hQ hM hN hw h hA hD hr hj
  obtain ⟨X⟩ := data_of_lift (p := p) (n := n) (s := s) hm hi hP hM
    (h.mono fun _ h => ⟨h.1,h.2.2.1,h.2.2.2.2.1⟩) hA
  obtain ⟨Y⟩ := data_of_lift (p := q) (n := l) (s := t) hk hi hQ hN
    (h.mono fun _ h => ⟨h.2.1,h.2.2.2.1,h.2.2.2.2.2.1⟩) hD
  exact X.separate Y hi hc hw (h.mono fun _ h => h.2.2.2.2.1)
    (h.mono fun _ h => h.2.2.2.2.2.2) hA hD hr hj

end
end ZilberPink.Legendre.CM.TripleCusp

/-!
## From logarithmic jets to the quadratic obstruction

The three excluded correspondences ensure that the two normalized
logarithms are nonzero and distinct. Order them by magnitude on the
ultrafilter. Relative to a bit bound for both matrices, the ratios
then satisfy the decay estimates of the quadratic obstruction.
-/

namespace ZilberPink.Legendre.CM.TripleCusp

open Coordinates Coordinates.UpperCharts Node TwoPoles PoleLimits Filter
open scoped Topology
open private Ordinary.square_bound from ZilberPink.BoundaryMatch.Ordinary
open private TwoPoles.log_bound TwoPoles.ratio from ZilberPink.BoundaryMatch.CuspLog
open private TwoPoles.affine_match from ZilberPink.BoundaryMatch.CuspGap
noncomputable section

private theorem log_cap {H : ℕ} (h : 0 < H) :
    ∃ b : ℕ, 5*(H:ℝ)^2 ≤ (2:ℝ)^b ∧ (b:ℝ)+1 ≤ (7/Real.log 2+2)*(1+Real.log H) := by
  let u := 1 + Real.log (H:ℝ)
  let v := 7*u / Real.log 2
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hu : 1 ≤ u := le_add_of_nonneg_right (Real.log_nonneg (Nat.one_le_cast.mpr h))
  have hv : 0 ≤ v := by unfold v; positivity
  refine ⟨⌈v⌉₊, (Ordinary.square_bound 5 h).trans ?_, ?_⟩
  · rw [show (2:ℝ)^⌈v⌉₊ = Real.exp ((⌈v⌉₊:ℝ)*Real.log 2) by
      rw [Real.exp_nat_mul, Real.exp_log (by positivity)], Real.exp_le_exp]
    rw [show |(5:ℝ)|+2 = 7 by norm_num]
    exact (div_le_iff₀ hl).mp (Nat.le_ceil v)
  rw [show (7 / Real.log 2 + 2) * (1 + Real.log (H:ℝ)) = v + 2*u by unfold v u; ring]
  linarith only [Nat.ceil_lt_add_one hv, hu]

/-- Off the set where both lifts exist, the cap need not be logarithmic. -/
private theorem bit_cap (w p q : ℂ) (M N : ℕ) (P Q : MatZ) :
    ∃ b : ℕ, (∀ i j, |P i j| ≤ 2^b) ∧ (∀ i j, |Q i j| ≤ 2^b) ∧ M ≤ 2^b ∧ N ≤ 2^b ∧
      (Lift w p M P → Lift w q N Q → (b:ℝ)+1 ≤ (7/Real.log 2+2)*(1+Real.log (↑(max M N):ℝ))) := by
  let H := max M N
  let R (i : Fin 2 × Fin 2) := max |(P i.1 i.2:ℝ)| |(Q i.1 i.2:ℝ)|
  suffices ∃ b : ℕ, (∀ i, R i ≤ (2:ℝ)^b) ∧ (H:ℝ) ≤ (2:ℝ)^b ∧
      (Lift w p M P → Lift w q N Q → (b:ℝ)+1 ≤ (7/Real.log 2+2)*(1+Real.log (H:ℝ))) by
    obtain ⟨b, hb, hH, he⟩ := this
    have hH' : H ≤ 2^b := by exact_mod_cast hH
    have hR (i j) : |(P i j:ℝ)| ≤ (2:ℝ)^b ∧ |(Q i j:ℝ)| ≤ (2:ℝ)^b := max_le_iff.mp (hb (i,j))
    exact ⟨b, fun i j => by exact_mod_cast (hR i j).1, fun i j => by exact_mod_cast (hR i j).2,
      (le_max_left ..).trans hH', (le_max_right ..).trans hH', he⟩
  by_cases h : Lift w p M P ∧ Lift w q N Q
  · have hH : 0 < H := h.1.pos.trans_le (le_max_left ..)
    obtain ⟨b, hb, he⟩ := log_cap hH
    have hf {d : ℕ} (hd : d ≤ H) : 5*(d:ℝ)^2 ≤ (2:ℝ)^b := le_trans (by gcongr) hb
    refine ⟨b, fun i => max_le ((h.1.matrix ..).trans (hf (le_max_left ..)))
      ((h.2.matrix ..).trans (hf (le_max_right ..))), ?_, fun _ _ => he⟩
    have : 1 ≤ (H:ℝ) := Nat.one_le_cast.mpr hH
    nlinarith
  obtain ⟨v, hv⟩ := Finite.exists_le R
  obtain ⟨b, hb⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).eventually
    (eventually_ge_atTop (max v (H:ℝ)))).exists
  exact ⟨b, fun i => ((hv i).trans (le_max_left ..)).trans hb, (le_max_right ..).trans hb,
    fun hp hq => (h ⟨hp,hq⟩).elim⟩

variable {m n k l : ℕ}

private theorem error_ne (hm : 0 < m) (hn : 0 < n) {w p : ℂ} (hw : Strip w) (s : ℤ)
    (he : ¬Correspondence (m*n) (Andre.j w) (Andre.j p)) :
    κ * (w - (n*p+s)/m) ≠ 0 := by
  intro hh
  have hv := (eq_div_iff (Nat.cast_ne_zero.mpr hm.ne')).mp
    (sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left κ_ne))
  exact he (TwoPoles.affine_match (zero_lt_one.trans_le hw.1) hn s (by linear_combination hv))

private theorem error_distinct (hm : 0 < m) (hk : 0 < k) (hl : 0 < l)
    {w p q : ℂ} (hp : Strip p) (s t : ℤ)
    (he : ¬Correspondence ((n*k)*(m*l)) (Andre.j p) (Andre.j q)) :
    κ * (w - (n*p+s)/m) ≠ κ * (w - (l*q+t)/k) := by
  intro hh
  have hv : ((n:ℂ)*p+s)/m = (l*q+t)/k := sub_right_inj.mp (mul_left_cancel₀ κ_ne hh)
  rw [div_eq_div_iff (Nat.cast_ne_zero.mpr hm.ne') (Nat.cast_ne_zero.mpr hk.ne')] at hv
  apply he
  apply TwoPoles.affine_match (zero_lt_one.trans_le hp.1) (mul_pos hm hl) ((m:ℤ)*t-k*s)
  push_cast
  linear_combination hv

variable {U : Ultrafilter ℕ} {X Y : ℕ → ℂ} {a : ℕ → ℝ} {t : ℂ → ℂ}

private theorem rapid_term (ht : AnalyticAt ℂ t 0) (ht₀ : t 0 = 1)
    (hx : Rapid U a (fun i => ‖(X i)⁻¹‖)) (hy : Rapid U a (fun i => ‖(Y i)⁻¹‖))
    (hr : Rapid U a (fun i => ‖Y i^n / X i^m - 1‖)) :
    Rapid U a (fun i => ‖cuspTerm t m n (X i) (Y i) / m‖) := by
  obtain ⟨C, _, h⟩ := TwoPoles.log_bound ht ht₀ m n
  let s i := ((X i)⁻¹, (Y i)⁻¹, Y i^n / X i^m - 1)
  have he : Tendsto s U (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr (hx.max (hy.max hr)).limit
  apply ((hx.max (hy.max hr)).scale (‖κ / (m:ℂ)‖ * C)).mono (.of_forall fun _ => norm_nonneg _)
  filter_upwards [he.eventually h] with i hi
  have he' : Complex.log (TwoPoles.ratio t m n (s i)) = cuspTerm t m n (X i) (Y i) := by
    simp [TwoPoles.ratio, s, cuspTerm]
  rw [he'] at hi
  rw [show cuspTerm t m n (X i) (Y i) / m =
    (κ / m) * (cuspTerm t m n (X i) (Y i) / κ) by
      rw [div_mul_div_comm, mul_comm (m:ℂ), mul_div_mul_left _ _ κ_ne], norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left hi (norm_nonneg _)

/-- The first two logarithmic jets suffice, with the larger error
as denominator. The orientation can be chosen on the ultrafilter. -/
theorem no_triple :
  ∀ {B : ModelObj} {hb : B.M.StableOverAlgebraics} {f g h : B.X → ℂ} {m n k l : ℕ},
    sdim (whole B.X) ≤ 1 → Scalar hb f → Scalar hb g → Scalar hb h →
    (∀ p, f p ≠ 0) → (∀ p, g p ≠ 0) → (∀ p, h p ≠ 0) →
    0 < m → 0 < n → 0 < k → 0 < l →
    ∀ (U : Ultrafilter ℕ) (w : ℕ → B.X) (σ : ℕ → ℂ ≃+* ℂ) (M N : ℕ → ℕ),
      let X := fun i => σ i (f (w i))
      let Y := fun i => σ i (g (w i))
      let Z := fun i => σ i (h (w i))
      let a := fun i => 1 + Real.log (↑(max (M i) (N i)) : ℝ)
      (∀ᶠ i in (U : Filter ℕ), 0 < M i ∧ 0 < N i ∧
        Correspondence (M i) (X i) (Y i) ∧ Correspondence (N i) (X i) (Z i) ∧
        ¬Correspondence (m*n) (X i) (Y i) ∧ ¬Correspondence (k*l) (X i) (Z i) ∧
        ¬Correspondence ((n*k)*(m*l)) (Y i) (Z i)) →
      Rapid U a (fun i => ‖(X i)⁻¹‖) → Rapid U a (fun i => ‖(Y i)⁻¹‖) →
      Rapid U a (fun i => ‖(Z i)⁻¹‖) →
      Rapid U a (fun i => ‖Y i^n / X i^m - 1‖) → Rapid U a (fun i => ‖Z i^l / X i^k - 1‖) → False := by
  intro B hb f g h m n k l hd hf hg hh fn gn hn hm hn' hk hl U v σ M N X Y Z a he hx hy hz hr hr'
  obtain ⟨u, hu, hu₀, hj⟩ := rational_cusp
  let A i := cuspTerm u m n (X i) (Y i) / m
  let D i := cuspTerm u k l (X i) (Z i) / k
  have hX := tendsto_zero_iff_norm_tendsto_zero.mpr hx.limit
  have hY := tendsto_zero_iff_norm_tendsto_zero.mpr hy.limit
  have hZ := tendsto_zero_iff_norm_tendsto_zero.mpr hz.limit
  have hR := tendsto_zero_iff_norm_tendsto_zero.mpr hr.limit
  have hR' := tendsto_zero_iff_norm_tendsto_zero.mpr hr'.limit
  obtain ⟨w, p, q, P, Q, s, t, _, _, hw, _, _, ha⟩ :=
    aligned (X := X) (Y := Y) (Z := Z) (n := n) (l := l) hu.analytic hu₀ hj hm hk
      (.of_forall fun i => (map_ne_zero (σ i)).mpr (fn _))
      (.of_forall fun i => (map_ne_zero (σ i)).mpr (gn _))
      (.of_forall fun i => (map_ne_zero (σ i)).mpr (hn _)) hX hY hZ
      (he.mono fun _ h => ⟨h.1, h.2.2.1⟩) (he.mono fun _ h => ⟨h.2.1, h.2.2.2.1⟩)
  have hs : ∀ᶠ i in (U : Filter ℕ),
      Lift (w i) (p i) (M i) (P i) ∧ Lift (w i) (q i) (N i) (Q i) ∧
      A i = κ * (w i - (n*p i+s)/m) ∧ D i = κ * (w i - (l*q i+t)/k) ∧
      A i ≠ 0 ∧ D i ≠ 0 ∧ A i ≠ D i := by
    filter_upwards [ha, he] with i hi hi'
    obtain ⟨e₁, e₂, e₃, hp, hq, eA, eD⟩ := hi
    obtain ⟨_, _, _, _, hu, hv, hz⟩ := hi'
    rw [← e₁, ← e₂] at hu
    rw [← e₁, ← e₃] at hv
    rw [← e₂, ← e₃] at hz
    refine ⟨hp, hq, eA, eD, ?_⟩
    change A i = _ at eA
    change D i = _ at eD
    rw [eA, eD]
    exact ⟨error_ne hm hn' hp.left s hu, error_ne hk hl hq.left t hv,
      error_distinct hm hk hl hp.right s t hz⟩
  choose b hP hQ hM hN hcap using fun i => bit_cap (w i) (p i) (q i) (M i) (N i) (P i) (Q i)
  have hc : ∀ᶠ i in (U : Filter ℕ), (b i : ℝ)+1 ≤ (7/Real.log 2+2)*a i :=
    hs.mono fun i hi => hcap i hi.1 hi.2.1
  have hA : Tiny U b A := Tiny.of_rapid (rapid_term hu.analytic hu₀ hx hy hr) hc
  have hD : Tiny U b D := Tiny.of_rapid (rapid_term hu.analytic hu₀ hx hz hr') hc
  have tiny {F : ℕ → ℂ} (hF : PowerRate U (fun i => (X i)⁻¹) F) : Tiny U b F :=
    Tiny.of_rapid (hF.rapid hx) hc
  rcases Ultrafilter.eventually_or.mp (Eventually.of_forall (f := (U : Filter ℕ))
    (fun i => le_total ‖D i‖ ‖A i‖)) with hle | hle
  · obtain ⟨c, hca, h₁, h₂⟩ := cusp_jets v σ hu hu₀ hj hf hg hh fn gn hn hd hm hn' hk
      hX hY hZ hR hR' (he.mono fun _ h => h.2.2.2.2.1) hle
    exact quadratic_obstruction U b w p q M N P Q m n k l s t κ A D c hm hn' hk hl κ_ne hca hP hQ hM hN hw
      hs hA hD (tiny h₁) (fun h => tiny (h₂ h))
  obtain ⟨c, hca, h₁, h₂⟩ := cusp_jets v σ hu hu₀ hj hf hh hg fn hn gn hd hk hl hm
    hX hZ hY hR' hR (he.mono fun _ h => h.2.2.2.2.2.1) hle
  refine quadratic_obstruction U b w q p N M Q P k l m n t s κ D A c hk hl hm hn' κ_ne hca hQ hP hN hM hw
    ?_ hD hA (tiny h₁) (fun h => tiny (h₂ h))
  filter_upwards [hs] with i hi
  obtain ⟨hp, hq, eA, eD, ha, hd, he⟩ := hi
  exact ⟨hq, hp, eD, eA, hd, ha, he.symm⟩

end
end ZilberPink.Legendre.CM.TripleCusp
