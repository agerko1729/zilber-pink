import Mathlib.Analysis.Complex.ExponentialBounds
import ZilberPink.CMHeightInvariant
import ZilberPink.Elliptic.CoefficientSize
import ZilberPink.Elliptic.Model
import ZilberPink.SchneiderFields

/-!
# A common denominator for both isogeny jets
-/

namespace ZilberPink.Schneider.Curve

open Legendre Legendre.CM RatioLog Precision.LineApprox
noncomputable section

variable {K : IntermediateField ℚ ℂ} [NumberField K]

theorem exp_le_two_pow (n : ℕ) : Real.exp n ≤ (2:ℝ)^(2*n) := by
  rw [←Real.log_le_log_iff (Real.exp_pos _) (by positivity),Real.log_exp,Real.log_pow,Nat.cast_mul,Nat.cast_ofNat]
  nlinarith only [mul_le_mul_of_nonneg_left (show (1:ℝ) ≤ 2*Real.log 2 by linarith [Real.log_two_gt_d9])
    (Nat.cast_nonneg (α:=ℝ) n)]

private theorem scaled_of_height {t : K} {n : ℕ} (hd : Module.finrank ℚ K ≤ n)
    (ht : absoluteHeight t ≤ n) : RatioLog.Scaled t (4*n^2) := by
  have hp : (0:ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos (R:=ℚ) (M:=K)
  have hl : Height.logHeight₁ t ≤ (n^2:ℕ) := by
    rw [Nat.cast_pow,pow_two]
    exact ((div_le_iff₀ hp).mp ht).trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hd) (Nat.cast_nonneg _))
  have he : Height.mulHeight₁ t ≤ (2:ℝ)^(2*n^2) :=
    ((Real.log_le_iff_le_exp (Height.mulHeight₁_pos _)).mp hl).trans (exp_le_two_pow _)
  obtain ⟨a,ha,hb,hi⟩ := ProjectiveHeight.exists_denominator t
  have hc := hb.trans he
  have h : a ≤ 2^(2*n^2) := by exact_mod_cast hc
  refine ⟨a,ha,h.trans (Nat.pow_le_pow_right (by decide) (by omega)),hi,fun σ => ?_⟩
  rw [map_mul,map_natCast,norm_mul,Complex.norm_natCast,show 4*n^2=2*n^2+2*n^2 by omega,pow_add]
  exact mul_le_mul hc ((HeightBox.norm_embedding_le_mulHeight₁ σ t).trans he) (norm_nonneg _) (by positivity)

omit [NumberField K] in
private theorem common_denominator {m : ℕ} (L : List K) (h : ∀ x ∈ L, RatioLog.Scaled x m) :
    ∃ a : ℕ, 0 < a ∧ a ≤ 2^(L.length*m) ∧ ∀ x ∈ L, Sized ((a:K)*x) (L.length*m) := by
  induction L with
  | nil => exact ⟨1,by decide,by simp,by simp⟩
  | cons x L ih =>
    obtain ⟨a,ha,ha',ha''⟩ := h x List.mem_cons_self
    obtain ⟨b,hb,hb',hb''⟩ := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    rw [List.length_cons,Nat.succ_mul,add_comm (L.length*m) m,pow_add]
    refine ⟨a*b,mul_pos ha hb,Nat.mul_le_mul ha' hb',?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hh
    · rw [Nat.cast_mul,mul_right_comm]
      exact ha''.mul (Sized.nat hb')
    rw [Nat.cast_mul,mul_assoc]
    exact (Sized.nat ha').mul (hb'' y hh)

omit [NumberField K] in
theorem RayInput.Cleared.mono {T : RayInput K} {a m n : ℕ} (h : T.Cleared a m) (hm : m ≤ n) :
    T.Cleared a n :=
  ⟨h.pos,h.small.trans (Nat.pow_le_pow_right (by decide) hm),
    ⟨h.left.x.mono hm,h.left.y.mono hm,h.left.h.mono hm⟩,
    ⟨h.right.x.mono hm,h.right.y.mono hm,h.right.h.mono hm⟩,h.speed₁.mono hm,h.speed₂.mono hm⟩

omit [NumberField K] in
private theorem clear_inputs (X Y G U V H s : K) (c d : ℤ) {m : ℕ} (hm : 1 ≤ m)
    (h : ∀ x ∈ [X,Y,G,U,V,H,s], RatioLog.Scaled x m) (hc : |c| ≤ 2^m) (hd : |d| ≤ 2^m) :
    let T : RayInput K := ⟨⟨X,Y,-G/2⟩,⟨U,V,-H/2⟩,s*d,s*c⟩
    ∃ a : ℕ, T.Cleared a (16*m) := by
  intro T
  let L := [X,Y,G,U,V,H,s]
  obtain ⟨a,ha,hb,hs⟩ := common_denominator L h
  change a ≤ 2^(7*m) at hb
  change ∀ x ∈ L, Sized ((a:K)*x) (7*m) at hs
  have h₂ : Sized (2:K) 1 := Sized.nat (i:=2) (by decide)
  have hh : Sized (-2:K) 1 := by simpa using Sized.int (K:=K) (i:= -2) (m:=1) (by decide)
  have hb' : 2*a ≤ 2^(16*m) := calc
    _ ≤ 2*2^(7*m) := Nat.mul_le_mul_left _ hb
    _ = 2^(7*m+1) := by rw [pow_succ,mul_comm]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have hxy (x : K) (hx : x ∈ L) : Sized ((↑(2*a):K)*x) (1+7*m) := by
    rw [Nat.cast_mul,Nat.cast_ofNat,mul_assoc]
    exact h₂.mul (hs x hx)
  have hG (x : K) (hx : x ∈ L) : Sized ((↑(2*a):K)^2*(-x/2)) (16*m) := by
    rw [show (↑(2*a):K)^2*(-x/2) = (-2:K)*a*((a:K)*x) by push_cast; ring]
    exact ((hh.mul (Sized.nat hb)).mul (hs x hx)).mono (by omega)
  have hv (i : ℤ) (hi : |i| ≤ 2^m) : Sized ((↑(2*a):K)*(s*i)) (16*m) := by
    rw [←mul_assoc]
    exact ((hxy s (by simp [L])).mul (Sized.int hi)).mono (by omega)
  have hp (x : K) (hx : x ∈ L) := (hxy x hx).mono (show 1+7*m ≤ 16*m by omega)
  exact ⟨2*a,by positivity,hb',
    ⟨hp X (by simp [L]),hp Y (by simp [L]),hG G (by simp [L])⟩,
    ⟨hp U (by simp [L]),hp V (by simp [L]),hG H (by simp [L])⟩,hv d hd,hv c hc⟩

/-- Given bounds on the bottom row and the arithmetic data, the
degree and height bounds give a common clearing scale. -/
theorem clear_arithmetic_model {D E : Curve} {u v : ℂ} {A : MatZ} {n : ℕ}
    (hn : 1 ≤ n) (hd : Module.finrank ℚ K ≤ n)
    (hr : ∀ i, |A 1 i| ≤ 2^(4*n^2))
    (h : ∀ z ∈ ({D.G,E.G,D.yFn u,E.yFn v,D.speed E A,D.H,E.H,D.xFn u,E.xFn v} : Set ℂ),
      ∃ t : K, (t:ℂ) = z ∧ absoluteHeight t ≤ n) :
    ∃ (T : RayInput K) (a : ℕ), T.Cleared a (64*n^2) ∧
      T.Realizes (algebraMap K ℂ) D E u v
        ((A 1 1:ℂ)/CM.row A D.tau 1) ((A 1 0:ℂ)/CM.row A D.tau 1) := by
  obtain ⟨X,hX,hX'⟩ := h (D.xFn u) (by simp)
  obtain ⟨Y,hY,hY'⟩ := h (D.yFn u) (by simp)
  obtain ⟨G,hG,hG'⟩ := h D.G (by simp)
  obtain ⟨U,hU,hU'⟩ := h (E.xFn v) (by simp)
  obtain ⟨V,hV,hV'⟩ := h (E.yFn v) (by simp)
  obtain ⟨H,hH,hH'⟩ := h E.G (by simp)
  obtain ⟨s,hs,hs'⟩ := h (D.speed E A) (by simp)
  let T : RayInput K := ⟨⟨X,Y,-G/2⟩,⟨U,V,-H/2⟩,s*A 1 1,s*A 1 0⟩
  have hh : ∀ x ∈ [X,Y,G,U,V,H,s], RatioLog.Scaled x (4*n^2) := by
    intro x hx
    apply scaled_of_height hd
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  obtain ⟨a,ha⟩ := clear_inputs X Y G U V H s _ _ (by nlinarith only [hn]) hh (hr 0) (hr 1)
  rw [show 16*(4*n^2)=64*n^2 by ring] at ha
  have he (i : Fin 2) : (algebraMap K ℂ) (s*A 1 i) = D.w * ((A 1 i:ℂ)/CM.row A D.tau 1) / E.w := by
    rw [map_mul,map_intCast,show (algebraMap K ℂ) s = D.speed E A from hs,speed]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  have hg (g : K) : (algebraMap K ℂ) (-g/2) = -(g:ℂ)/2 := by rw [map_div₀,map_neg,map_ofNat]; rfl
  exact ⟨T,a,ha,⟨hX,hY,(hg G).trans (by rw [hG])⟩,⟨hU,hV,(hg H).trans (by rw [hH])⟩,he 1,he 0⟩

end
end ZilberPink.Schneider.Curve

/-!
## Polynomial bounds for arithmetic isogeny data

At reduced periods the entries of the bottom row are bounded
linearly in the determinant. Their binary lengths and the
arithmetic data of both jets have a common polynomial bound.
-/

namespace ZilberPink.Schneider.Curve

open Legendre Legendre.CM Precision.LineApprox RatioLog
noncomputable section

theorem bottom_row_bound {A : MatZ} {z : ℂ} (hA : 0 < A.det)
    (hr : |z.re| ≤ 1) (hi : 1/2 ≤ z.im) (hj : 1/2 ≤ (frac A z).im) (i : Fin 2) :
    |A 1 i| ≤ 6*A.det := by
  by_cases h : A 1 0 = 0
  · have hd : |A 1 1| ≤ A.det := by
      apply Int.le_of_dvd hA
      rw [abs_dvd,Matrix.det_fin_two,h,mul_zero,sub_zero]
      exact dvd_mul_left ..
    fin_cases i
    · change |A 1 0| ≤ _
      rw [h,abs_zero]
      omega
    exact hd.trans (by omega)
  let r := CM.row A z 1
  have hz : 0 < z.im := by linarith
  have hp : 0 < ‖r‖ := norm_pos_iff.mpr (row_ne hA hz)
  have hh : |(A 1 0:ℝ)| * z.im ≤ ‖r‖ := by
    have ht := Complex.abs_im_le_norm r
    rw [show r.im = (A 1 0:ℝ)*z.im by simp [r,CM.row],abs_mul,abs_of_pos hz] at ht
    exact ht
  have hv : z.im ≤ ‖r‖ :=
    (le_mul_of_one_le_left hz.le (show 1 ≤ |(A 1 0:ℝ)| by exact_mod_cast Int.one_le_abs h)).trans hh
  have hf : (frac A z).im * ‖r‖^2 = (A.det:ℝ)*z.im :=
    (eq_div_iff (pow_ne_zero 2 hp.ne')).mp (by rw [frac_im,←Complex.sq_norm])
  have ht : ‖r‖ ≤ 2*(A.det:ℝ) := by
    apply le_of_mul_le_mul_right _ hp
    have hb := mul_le_mul_of_nonneg_right hj (sq_nonneg ‖r‖)
    rw [hf] at hb
    nlinarith only [hb,mul_le_mul_of_nonneg_left hv (show 0 ≤ (A.det:ℝ) by exact_mod_cast hA.le)]
  have hc : |(A 1 0:ℝ)| ≤ 2*‖r‖ := by linarith only [hh,mul_le_mul_of_nonneg_left hi (abs_nonneg (A 1 0:ℝ))]
  have hd : |(A 1 1:ℝ)| ≤ ‖r‖ + |(A 1 0:ℝ)| := by
    rw [show (A 1 1:ℝ) = r.re - (A 1 0:ℝ)*z.re by simp [r,CM.row]]
    refine (abs_sub _ _).trans (add_le_add (Complex.abs_re_le_norm r) ?_)
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) hr
  have he : |(A 1 i:ℝ)| ≤ 6*(A.det:ℝ) := by
    fin_cases i
    · change |(A 1 0:ℝ)| ≤ _
      linarith only [hc,ht,hp]
    change |(A 1 1:ℝ)| ≤ _
    linarith only [hc,hd,ht]
  exact_mod_cast he

private theorem entry_bits {b N : ℕ} (hb : 2 ≤ b) (hN : 0 < N) (hl : Real.log N ≤ b) :
    6*(N:ℤ) ≤ 2^(4*b) := by
  have hn : (N:ℝ) ≤ Real.exp b := (Real.log_le_iff_le_exp (Nat.cast_pos.mpr hN)).mp hl
  have hk : (N:ℤ) ≤ 2^(2*b) := by exact_mod_cast hn.trans (exp_le_two_pow b)
  calc
    _ ≤ 2^3 * 2^(2*b) := mul_le_mul (by norm_num) hk (by positivity) (by positivity)
    _ ≤ _ := by rw [←pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)

private theorem cost_bounds {K : IntermediateField ℚ ℂ} [NumberField K] (x : K) :
    (Module.finrank ℚ K:ℝ) ≤ parameterCost x ∧ absoluteHeight x ≤ parameterCost x := by
  have h := Height.zero_le_logHeight₁ x
  have hd : 1 ≤ (Module.finrank ℚ K:ℝ) := by exact_mod_cast Module.finrank_pos (R:=ℚ) (M:=K)
  exact ⟨le_add_of_nonneg_right h,(div_le_self h hd).trans (le_add_of_nonneg_left (by positivity))⟩

private theorem ray_of_bottom_bound :
    ∃ e : ℕ, ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (x y : K)
      (D E : Curve) (u v : ℂ) (N : ℕ) (A : MatZ) (b : ℕ), D.Normalized → E.Normalized →
      (x:ℂ) = Delta.J D.tau → (y:ℂ) = Delta.J E.tau →
      u ∉ D.L.lattice → v ∉ E.L.lattice →
      D.xFn u ∈ ({0,1,2,3} : Set ℂ) → E.xFn v ∈ ({0,1,2,3} : Set ℂ) →
      0 < N → A.det = N → frac A D.tau = E.tau → (∀ i, |A 1 i| ≤ 6*(N:ℤ)) →
      parameterCost x + parameterCost y + Real.log N ≤ b →
      ∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F) (T : RayInput F) (a : ℕ),
        Module.finrank ℚ F ≤ b^e ∧ T.Cleared a (b^e) ∧
          T.Realizes (algebraMap F ℂ) D E u v ((A 1 1:ℂ)/CM.row A D.tau 1) ((A 1 0:ℂ)/CM.row A D.tau 1) := by
  obtain ⟨C,hC,h⟩ := joint_arithmetic_model
  obtain ⟨k,hk⟩ := exists_nat_gt (1728+C)
  refine ⟨6+(k+1)*2,?_⟩
  intro K _ x y D E u v N A b hD hE hx hy hu hv hdu hev hN hA ht hr hcost
  obtain ⟨F,hF,_,hd,hh⟩ := h K x y D E u v N A hD hE hx hy hu hv hdu hev hN hA ht.symm
  have hl := Real.log_nonneg (show 1 ≤ (N:ℝ) by exact_mod_cast hN)
  have hX := one_le_parameterCost x
  have hY := one_le_parameterCost y
  have hb : 2 ≤ b := by exact_mod_cast (show 2 ≤ (b:ℝ) by linarith only [hl,hX,hY,hcost])
  let n := b^(k+1)
  have hn : b ≤ n := Nat.le_self_pow (by omega) _
  have h₁ : 1 ≤ n := by omega
  have hj : 1728 + C ≤ (b:ℝ)^k := hk.le.trans (by
    exact_mod_cast Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hb k))
  have hq : (1728+C)*(b:ℝ) ≤ n := by
    rw [show (n:ℝ) = (b:ℝ)^k * b by simp [n,pow_succ]]
    exact mul_le_mul_of_nonneg_right hj (Nat.cast_nonneg _)
  have hdeg : Module.finrank ℚ F ≤ n := by
    have ha : (Module.finrank ℚ K:ℝ) ≤ b := by linarith only [(cost_bounds x).1,hY,hl,hcost]
    refine hd.trans ?_
    exact_mod_cast (mul_le_mul (show (1728:ℝ) ≤ 1728+C by linarith) ha (by positivity) (by positivity)).trans hq
  have hheight : absoluteHeight x + absoluteHeight y + Real.log N + C ≤ n := by
    have hc := le_mul_of_one_le_right hC (show 1 ≤ (b:ℝ) by exact_mod_cast (show 1 ≤ b by omega))
    linarith only [hcost,(cost_bounds x).2,(cost_bounds y).2,hq,hc,Nat.cast_nonneg (α:=ℝ) b]
  have hrow (i) : |A 1 i| ≤ 2^(4*n^2) := (hr i).trans ((entry_bits hb hN (by linarith only [hcost,hX,hY])).trans
    (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left 4 (hn.trans (Nat.le_self_pow (by decide) n)))))
  obtain ⟨T,a,hT,hm⟩ := clear_arithmetic_model (D:=D) (E:=E) (u:=u) (v:=v) h₁ hdeg hrow (fun z hz =>
    let ⟨t,he,hb⟩ := hh z hz
    ⟨t,he,hb.trans hheight⟩)
  have he : 64*n^2 ≤ b^(6+(k+1)*2) := by
    rw [pow_add,pow_mul]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hb 6)
  exact ⟨F,hF,T,a,hdeg.trans ((show n ≤ 64*n^2 by nlinarith only [h₁]).trans he),hT.mono he,hm⟩

/-- The exponent is independent of the periods, marks and matrix. -/
theorem arithmetic_ray_input :
    ∃ e : ℕ, ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (x y : K)
      (D E : Curve) (u v : ℂ) (N : ℕ) (A : MatZ) (b : ℕ), D.Normalized → E.Normalized →
      (x:ℂ) = Delta.J D.tau → (y:ℂ) = Delta.J E.tau →
      u ∉ D.L.lattice → v ∉ E.L.lattice →
      D.xFn u ∈ ({0,1,2,3} : Set ℂ) → E.xFn v ∈ ({0,1,2,3} : Set ℂ) →
      0 < N → A.det = N → frac A D.tau = E.tau →
      |D.tau.re| ≤ 1 → 1/2 ≤ D.tau.im → 1/2 ≤ E.tau.im →
      parameterCost x + parameterCost y + Real.log N ≤ b →
      ∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F) (T : RayInput F) (a : ℕ),
        Module.finrank ℚ F ≤ b^e ∧ T.Cleared a (b^e) ∧
          T.Realizes (algebraMap F ℂ) D E u v ((A 1 1:ℂ)/CM.row A D.tau 1) ((A 1 0:ℂ)/CM.row A D.tau 1) := by
  obtain ⟨e,h⟩ := ray_of_bottom_bound
  refine ⟨e,?_⟩
  intro K _ x y D E u v N A b hD hE hx hy hu hv hdu hev hN hA ht hr hi hj hb
  have hp : 0 < A.det := hA.symm ▸ Nat.cast_pos.mpr hN
  refine h K x y D E u v N A b hD hE hx hy hu hv hdu hev hN hA ht ?_ hb
  intro i
  rw [←hA]
  exact bottom_row_bound hp hr hi (ht.symm ▸ hj) i

/-- No reduction condition on the period is needed for a single curve. -/
theorem arithmetic_seed :
    ∃ e : ℕ, ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (x : K)
      (D : Curve) (u β : ℂ) (d : ℕ), D.Normalized → (x:ℂ) = Delta.J D.tau →
      u ∉ D.L.lattice → D.xFn u ∈ ({0,1,2,3} : Set ℂ) → RatioLog.Bounded β d d →
      ∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F) (m : ℕ) (T : Seed F m),
        Module.finrank ℚ F ≤ m ∧ (m:ℝ) ≤ (parameterCost x + d + 2)^e ∧
          T.Matches (algebraMap F ℂ) D u β := by
  obtain ⟨e,h⟩ := ray_of_bottom_bound
  refine ⟨2*e+1,?_⟩
  intro K _ x D u β d hD hx hu hdu hβ
  obtain ⟨E,hE,v,hv,hd,hv'⟩ := hβ
  have hdp : 0 < d := Module.finrank_pos.trans_le hd
  let B := parameterCost x + d + 2
  have hB : 3 ≤ B := by unfold B; linarith only [one_le_parameterCost x,Nat.cast_nonneg (α:=ℝ) d]
  have hd' : (d:ℝ) ≤ B := by unfold B; linarith only [one_le_parameterCost x]
  let b := 2*⌈B⌉₊
  have hb₀ : 0 < b := by unfold b; positivity
  have hb : (b:ℝ) ≤ B^2 := by
    simp only [b,Nat.cast_mul,Nat.cast_ofNat]
    nlinarith only [hB,Nat.ceil_lt_add_one (show 0 ≤ B by linarith)]
  have hcost : parameterCost x + parameterCost x + Real.log (1:ℕ) ≤ b := by
    simp only [Nat.cast_one,Real.log_one,add_zero,b,Nat.cast_mul,Nat.cast_ofNat]
    have h' : parameterCost x ≤ B := by unfold B; linarith only [Nat.cast_nonneg (α:=ℝ) d]
    linarith only [h',Nat.le_ceil B]
  have hr (i : Fin 2) : |(1:MatZ) 1 i| ≤ 6*((1:ℕ):ℤ) := by fin_cases i <;> decide
  obtain ⟨L,hL,U,a,hL',hU,hU'⟩ := h K x x D D u u 1 1 b hD hD hx hx hu hu hdu hdu
    (by decide) (by simp) (by simp [frac,CM.row]) hr hcost
  let F := L ⊔ E
  have : NumberField F := NumberField.of_module_finite ℚ F
  let f := (IntermediateField.inclusion (show L ≤ F from le_sup_left)).toRingHom
  let g := (IntermediateField.inclusion (show E ≤ F from le_sup_right)).toRingHom
  let m := b^e * d
  have hm : b^e ≤ m := Nat.le_mul_of_pos_right _ hdp
  have hm' : d ≤ m := Nat.le_mul_of_pos_left _ (pow_pos hb₀ _)
  obtain ⟨t,ht,ht',ht''⟩ := hv'.mono hm'
  have hT := hU.mono hm
  let T : Seed F m := ⟨a,t,_,_,_,_,hT.pos,ht,hT.small,ht',
    hT.left.x.map f,hT.left.y.map f,hT.left.h.map f,ht''.map g⟩
  refine ⟨F,inferInstance,m,T,(IntermediateField.finrank_sup_le L E).trans (Nat.mul_le_mul hL' hd),?_,?_⟩
  · change (m:ℝ) ≤ B^(2*e+1)
    rw [show (m:ℝ) = (b:ℝ)^e*d by simp [m],pow_succ,pow_mul]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) hb _) hd' (by positivity) (by positivity)
  change (a:ℂ)*(U.left.x:ℂ) = a*D.xFn u ∧ (a:ℂ)*(U.left.y:ℂ) = a*D.yFn u ∧
    (a:ℂ)^2*(U.left.h:ℂ) = (a:ℂ)^2*(-D.G/2) ∧ (t:ℂ)*(v:ℂ) = t*β
  exact ⟨congrArg _ hU'.left.x_eq,congrArg _ hU'.left.y_eq,congrArg _ hU'.left.h_eq,congrArg _ hv⟩

end
end ZilberPink.Schneider.Curve
