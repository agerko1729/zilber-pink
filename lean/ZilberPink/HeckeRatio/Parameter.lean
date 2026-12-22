import ZilberPink.Elliptic.Model
import ZilberPink.RatioLogFormat

/-!
# Algebraic parameters of a Hecke transformation

After clearing one fixed denominator, assume a polynomial bound
on the conjugates of the discriminant multiplier. Adjoining a
fixed algebraic constant and a specified twelfth root costs only
a constant factor in degree. Ordinary height inequalities then
bound the degree, denominator and conjugates of the parameters
needed for separation.
-/

namespace ZilberPink.RatioLog

open Precision Precision.LineApprox IntermediateField
open scoped NumberField
noncomputable section

variable {K : IntermediateField ℚ ℂ} [NumberField K] {x y : K} {n m : ℕ}

theorem height_div (hx : HeightLE x m) (hy : HeightLE y n) : HeightLE (x/y) (m+n) := by
  have hi : HeightLE y⁻¹ n := by simpa only [HeightLE,Height.logHeight₁_inv] using hy
  rw [div_eq_mul_inv]
  exact hx.mul hi

theorem height_sub (hx : HeightLE x m) (hy : HeightLE y n) : HeightLE (x-y) (m+n+1) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

theorem height_scaled (h : Scaled x m) : HeightLE x (2*m) := by
  obtain ⟨a,ha,hb,hc⟩ := h
  have ht := height_div (HeightLE.iff_mulHeight.mpr hc.height)
    (HeightLE.iff_mulHeight.mpr (Sized.nat (K:=K) hb).height)
  rwa [mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr ha.ne'),←two_mul] at ht

theorem height_iff : HeightLE x m ↔ absoluteHeight x ≤ (m:ℝ)*Real.log 2 := by
  rw [HeightLE,absoluteHeight,div_le_iff₀ (Nat.cast_pos.mpr Module.finrank_pos),mul_right_comm]

theorem bounded_height (hx : HeightLE x m) {D : ℕ} (hd : Module.finrank ℚ K ≤ D) :
    Bounded (x:ℂ) D (2*(m*D)) := by
  let u := m*D
  have he : Height.mulHeight₁ x ≤ (2:ℝ)^u := (HeightLE.iff_mulHeight.mp hx).trans
    (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ hd))
  obtain ⟨a,ha,hb,hi⟩ := ProjectiveHeight.exists_denominator x
  have hc := hb.trans he
  have hc' : a ≤ 2^u := by exact_mod_cast hc
  refine ⟨K,inferInstance,x,rfl,hd,a,ha,hc'.trans (Nat.pow_le_pow_right (by decide) (by omega)),
    hi,fun σ => ?_⟩
  rw [map_mul,map_natCast,norm_mul,Complex.norm_natCast,show 2*(m*D) = u+u by omega,pow_add]
  exact mul_le_mul hc ((HeightBox.norm_embedding_le_mulHeight₁ σ x).trans he) (norm_nonneg _) (by positivity)

private theorem bounded_parameters {N : ℕ} (hN : 0 < N) (hN' : N ≤ 2^m) (hm : 0 < m)
    {u r : K} (hu : HeightLE u (2*m)) (hr : HeightLE r (2*m)) (hr' : (r:ℂ) ≠ 0)
    {c l : ℤ} (hc : |c| ≤ 2^m) (hl : |l| ≤ 2^m) {D : ℕ} (hd : 12*Module.finrank ℚ K ≤ D) :
    let k := 2*((40*m)*D)
    Bounded ((u:ℂ)*((l:ℂ)/N)^12) k k ∧
      ∀ α : ℂ, α^12*(u:ℂ) = (N:ℂ)^12*(r:ℂ) → Bounded (((l:ℂ)-α-N/α)/c) k k := by
  let k := 2*((40*m)*D)
  have hdk : D ≤ k := by unfold k;nlinarith
  have hN₁ := HeightLE.iff_mulHeight.mpr (Sized.nat (K:=K) hN').height
  have hl₁ := HeightLE.iff_mulHeight.mpr (Sized.int (K:=K) hl).height
  constructor
  · have h : HeightLE (u*((l:K)/N)^12) (40*m) :=
      (hu.mul ((height_div hl₁ hN₁).pow 12)).mono (by omega)
    exact (bounded_height h (D:=D) (by omega)).mono hdk le_rfl
  intro α hα
  have hu' : (u:ℂ) ≠ 0 := by
    intro h
    rw [h,mul_zero] at hα
    exact mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr hN.ne')) hr' hα.symm
  let s := (N:K)^12*r/u
  have hs : HeightLE s (16*m) :=
    (height_div ((hN₁.pow 12).mul hr) hu).mono (by omega)
  have hroot : α^12 = (s:ℂ) := (eq_div_iff hu').mpr hα
  obtain ⟨F,hF,_,ha,hD,hh⟩ := Legendre.CM.Node.root_field_height s (by decide : 0 < 12) hroot
  letI := hF
  let a : F := ⟨α,ha⟩
  have ha' : HeightLE a (16*m) := by
    apply height_iff.mpr
    have hz := height_iff.mp hs
    have he : 0 ≤ absoluteHeight a := by unfold absoluteHeight;positivity
    change (12:ℝ)*absoluteHeight a = absoluteHeight s at hh
    linarith only [hz,hh,he]
  have hN₂ := HeightLE.iff_mulHeight.mpr (Sized.nat (K:=F) hN').height
  have hl₂ := HeightLE.iff_mulHeight.mpr (Sized.int (K:=F) hl).height
  have hc₂ := HeightLE.iff_mulHeight.mpr (Sized.int (K:=F) hc).height
  have ht : HeightLE (((l:F)-a-N/a)/c) (40*m) :=
    (height_div (height_sub (height_sub hl₂ ha') (height_div hN₂ ha')) hc₂).mono (by omega)
  exact (bounded_height ht (hD.trans hd)).mono hdk le_rfl

/-- A degree, denominator and conjugate bound on the multiplier
bounds both parameters even after a fixed change of slope. -/
theorem bounded_multiplier {R : ℂ} (hr : IsAlgebraic ℚ R) (hr' : R ≠ 0) :
    ∃ M : ℕ, ∀ (k : ℕ) (u : ℂ), Bounded u k k → ∀ {N : ℕ}, 0 < N → N ≤ 2^k →
      ∀ (c l : ℤ), |c| ≤ 2^k → |l| ≤ 2^k →
        Bounded (u*((l:ℂ)/N)^12) (M*k^2) (M*k^2) ∧
        ∀ α : ℂ, α^12*u = (N:ℂ)^12*R → Bounded (((l:ℂ)-α-N/α)/c) (M*k^2) (M*k^2) := by
  obtain ⟨d,s,h⟩ := exists_bounded hr
  refine ⟨960*d*(s+1),fun k u hu N hN hN' c l hc hl => ?_⟩
  obtain ⟨F,hF,a,b,ha,hb,hd,⟨V⟩⟩ := h.join hu
  letI := hF
  have hk : 0 < k := by
    have hp := Module.finrank_pos (R:=ℚ) (M:=F)
    by_contra! he
    rw [show k=0 by omega,mul_zero] at hd
    omega
  let t := (s+1)*k
  have hs : s ≤ t := (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ hk)
  have hk' : k ≤ t := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have ha' := height_scaled (x:=a) ⟨V.a,V.apos,V.a_le,V.first⟩
  have hb' := height_scaled (x:=b) ⟨V.b,V.bpos,V.b_le,V.second⟩
  have hi : (2:ℤ)^k ≤ 2^t := pow_le_pow_right₀ (by norm_num) hk'
  rw [←ha,←hb,show 960*d*(s+1)*k^2 = 2*((40*t)*(12*(d*k))) by unfold t;ring]
  exact bounded_parameters hN (hN'.trans (Nat.pow_le_pow_right (by decide) hk'))
    (hk.trans_le hk') (hb'.mono (by omega)) (ha'.mono (by omega)) (ha.trans_ne hr')
    (hc.trans hi) (hl.trans hi) (Nat.mul_le_mul_left _ hd)

theorem binary_budget (Y : ℝ) (hY : 1 ≤ Y) (a : ℕ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (N : ℕ), 0 < N → ∃ m : ℕ,
      a < m ∧ Y*(N:ℝ)^12 ≤ (2:ℝ)^m ∧ (m:ℝ) ≤ L*(1+Real.log N) := by
  have h2 := Real.log_pos (show (1:ℝ)<2 by norm_num)
  have hy := Real.log_nonneg hY
  let A := (a:ℝ)+2+Real.log Y/Real.log 2
  let B := 12/Real.log 2
  have hA : 0 ≤ A := by unfold A;positivity
  have hB : 0 ≤ B := by unfold B;positivity
  refine ⟨A+B,add_nonneg hA hB,fun N hN => ?_⟩
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hn := Real.log_nonneg hN'
  let x := (Real.log Y + 12*Real.log N)/Real.log 2
  have hx : 0 ≤ x := by unfold x;positivity
  let m := a + 1 + ⌈x⌉₊
  have hm : x ≤ (m:ℝ) := (Nat.le_ceil x).trans (Nat.cast_le.mpr (by unfold m;omega))
  refine ⟨m,by unfold m;omega,?_,?_⟩
  · apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    exact (div_le_iff₀ h2).mp hm
  have h : (m:ℝ) ≤ (a:ℝ)+2+x := by
    simp only [m,Nat.cast_add,Nat.cast_one]
    linarith only [Nat.ceil_lt_add_one hx]
  calc
    _ ≤ (a:ℝ)+2+x := h
    _ = A+B*Real.log N := by unfold A B x;ring
    _ ≤ _ := by nlinarith only [hB,mul_nonneg hA hn]

/-- The same bound covers the two algebraic parameters and every
choice of the specified root. Its size grows at most linearly in
the product of the coefficient-field degree and $1+\log N$. -/
theorem hecke_parameter_bound {R : ℂ} (hr : IsAlgebraic ℚ R) (hr' : R ≠ 0)
    (M : ℝ) {B : ℕ} (hb : 0 < B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ), 0 < N →
      ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (u : K),
      IsIntegral ℤ ((B:K)*u) → (∀ σ : K →+* ℂ, ‖σ u‖ ≤ M*(N:ℝ)^12) →
      ∀ (c l : ℤ), |(c:ℝ)| ≤ M*N → |(l:ℝ)| ≤ M*N → ∃ k : ℕ,
        (k:ℝ) ≤ C*(Module.finrank ℚ K:ℝ)*(1+Real.log N) ∧
        Bounded ((u:ℂ)*((l:ℂ)/N)^12) k k ∧
        ∀ α : ℂ, α^12*(u:ℂ) = (N:ℂ)^12*R → Bounded (((l:ℂ)-α-N/α)/c) k k := by
  obtain ⟨d,a,F,hF,r,hR,hd,ha⟩ := exists_bounded hr
  letI := hF
  have hb' : (1:ℝ) ≤ B := by exact_mod_cast hb
  let Y := (B:ℝ)*(|M|+1)
  have hM : 1 ≤ |M|+1 := by linarith [abs_nonneg M]
  have hY : 1 ≤ Y := one_le_mul_of_one_le_of_one_le hb' hM
  obtain ⟨L,hL,h⟩ := binary_budget Y hY a
  refine ⟨960*(d:ℝ)*L,by positivity,?_⟩
  intro N hN K _ u hu hu' c l hc hl
  obtain ⟨m,hm,he,hm'⟩ := h N hN
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hN₁ : (N:ℝ) ≤ (N:ℝ)^12 := by
    simpa only [pow_one] using (pow_le_pow_right₀ hN' (show 1 ≤ 12 by decide))
  have hN₂ : N ≤ 2^m := by
    have hp := hN₁.trans ((le_mul_of_one_le_left (by positivity) hY).trans he)
    exact_mod_cast hp
  have hB : B ≤ 2^m := by
    have hp : (B:ℝ) ≤ Y := le_mul_of_one_le_right (by positivity) hM
    have hh := hp.trans ((le_mul_of_one_le_right (by positivity) (hN'.trans hN₁)).trans he)
    exact_mod_cast hh
  have hM' : M ≤ |M|+1 := by linarith [le_abs_self M]
  have hMY : M ≤ Y := hM'.trans (le_mul_of_one_le_left (by positivity) hb')
  have h' := (mul_le_mul hMY hN₁ (by positivity) (by positivity)).trans he
  have hc' : |c| ≤ 2^m := by exact_mod_cast hc.trans h'
  have hl' : |l| ≤ 2^m := by exact_mod_cast hl.trans h'
  have ht : Scaled u m := by
    refine ⟨B,hb,hB,hu,fun σ => ?_⟩
    rw [map_mul,map_natCast,norm_mul,Complex.norm_natCast]
    calc
      _ ≤ (B:ℝ)*((|M|+1)*(N:ℝ)^12) := mul_le_mul_of_nonneg_left
        ((hu' σ).trans (mul_le_mul_of_nonneg_right hM' (by positivity))) (by positivity)
      _ ≤ _ := by rw [←mul_assoc];exact he
  let J := F ⊔ K
  have : NumberField J := NumberField.of_module_finite ℚ J
  let f := (inclusion (show F ≤ J from le_sup_left)).toRingHom
  let g := (inclusion (show K ≤ J from le_sup_right)).toRingHom
  let D := 12*(d*Module.finrank ℚ K)
  have hD : 12*Module.finrank ℚ J ≤ D :=
    Nat.mul_le_mul_left _ ((finrank_sup_le F K).trans (Nat.mul_le_mul_right _ hd))
  let k := 2*((40*m)*D)
  refine ⟨k,?_,?_⟩
  · have hh := mul_le_mul_of_nonneg_right hm' (by positivity : 0 ≤ 960*(d:ℝ)*Module.finrank ℚ K)
    simp only [k,D,Nat.cast_mul,Nat.cast_ofNat]
    linarith only [hh]
  rw [←hR]
  exact bounded_parameters hN hN₂ (by omega) (height_scaled (ht.map g))
    (height_scaled ((ha.mono hm.le).map f)) (hR.trans_ne hr') hc' hl' hD

end
end ZilberPink.RatioLog
