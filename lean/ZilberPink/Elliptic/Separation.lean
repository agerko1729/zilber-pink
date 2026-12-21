import ZilberPink.Elliptic.Inputs
import ZilberPink.Elliptic.Slopes
import ZilberPink.SchneiderArithmetic
import ZilberPink.SchneiderNonzero

/-!
# Uniform separation of a non-CM period from an algebraic slope

Use the two-variable integer grid to construct a ray through the
same center twice. The arithmetic lower bound depends on the
first nonzero order, which may exceed the order imposed by the
linear equations.
-/

namespace ZilberPink.Schneider

open CauchyJet RatioLog
noncomputable section

variable {L : ℕ}

namespace Curve

/-- Extend the grid by zeros in each direction, ignoring the third coordinate. -/
def gridTable (c : Grid L → ℤ) : Table L :=
  Fin.snoc (fun i => Fin.snoc (fun j k => if k = 0 then c (i,j) else 0) 0) 0

theorem ray_gridTable (D : Curve) (u s : ℂ) (c : Grid L → ℤ) :
    D.ray D (gridTable c) u u 1 0 s = D.signal u c s := by
  funext t
  have he (x y z : ℂ) : planeValue (gridTable c) x y z =
      ∑ i : Fin L, ∑ j : Fin L, (c (i,j):ℂ) * (x^i.val * y^j.val) := by
    have hk (v : ℤ) (a b : ℂ) :
        (∑ k : Fin (L+1), ((if k = 0 then v else 0 : ℤ):ℂ) * a * b * z^k.val) = v * (a*b) := by
      rw [Finset.sum_eq_single 0]
      · simp [mul_assoc]
      · intro k _ hn
        simp [hn]
      · simp
    rw [planeValue,Fin.sum_univ_castSucc]
    simp only [gridTable,Fin.snoc_castSucc,Fin.snoc_last,Pi.zero_apply,
      Int.cast_zero,zero_mul,Finset.sum_const_zero,add_zero,Fin.val_castSucc]
    apply Finset.sum_congr rfl
    intro i _
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc,Fin.snoc_last,Pi.zero_apply,
      Int.cast_zero,zero_mul,Finset.sum_const_zero,add_zero,Fin.val_castSucc,hk]
  simp only [ray,he,signal,Grid,Fintype.sum_prod_type,line,one_mul]

theorem gridTable_bound {c : Grid L → ℤ} {J : ℕ} (hc : ∀ i, |c i| ≤ 2^J) :
    ∀ i j k, ‖(gridTable c i j k:ℂ)‖ ≤ Real.exp J := by
  have hb : (2:ℝ)^J ≤ Real.exp J := by
    rw [←mul_one (J:ℝ),Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp 1]) _
  intro i j k
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp [gridTable,Real.exp_nonneg]
  refine Fin.lastCases ?_ (fun j => ?_) j
  · simp [gridTable,Real.exp_nonneg]
  simp only [gridTable,Fin.snoc_castSucc]
  split
  · refine le_trans ?_ hb
    rw [Complex.norm_intCast]
    exact_mod_cast hc (i,j)
  · simp [Real.exp_nonneg]

end Curve

/-- Choose a grid auxiliary whose first surviving jet has a quantitative
lower bound from the product formula for the seed field. -/
theorem Seed.Matches.first_ray {K : Type} [Field K] [NumberField K] {m N k : ℕ}
    {F : Seed K m} {σ : K →+* ℂ} {D : Curve} {u : D.Center} {s : ℂ}
    (hF : F.Matches σ D u.z s) (hs : 0 < s.im) (hk : Module.finrank ℚ K ≤ k)
    (hw : ‖D.w‖ ≤ RatioLog.b m) (hL : L*L ≤ 2^m) (hd : 6*k*N < L*L)
    (hN : N ≤ (L+2)^6) (hsmall : 2*L+2*(L+2)^6+6 ≤ 2^m) :
    let J := m+expense m L N+3
    ∃ c : Curve.Table L, (∀ i j l, ‖(c i j l:ℂ)‖ ≤ Real.exp J) ∧
      ∃ H, N ≤ H ∧ H ≤ (L+2)^6 ∧
      (∀ j < H, coefficient (D.ray D c u.z u.z 1 0 s) j = 0) ∧
      1 ≤ RatioLog.b (testCost m L H J k) * ‖coefficient (D.ray D c u.z u.z 1 0 s) H‖ := by
  classical
  intro J
  obtain ⟨c,hc,hbound,hzero⟩ := F.exists_auxiliary hL (show 2*L+2*N+6 ≤ 2^m by omega)
    (lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 6 hk)) hd)
  obtain ⟨r,hr,hne⟩ := u.nonzero_signal hs hc
  have hx : ∃ j, coefficient (D.signal u.z c s) j ≠ 0 := ⟨r,hne⟩
  let H := Nat.find hx
  have he : coefficient (D.signal u.z c s) H ≠ 0 := Nat.find_spec hx
  have hH : H ≤ (L+2)^6 := (Nat.find_min' hx hne).trans hr
  have hn : N ≤ H := le_of_not_gt fun h => he (hF.vanish (hzero H h))
  refine ⟨Curve.gridTable c,Curve.gridTable_bound hbound,H,hn,hH,?_⟩
  rw [D.ray_gridTable]
  refine ⟨fun j hj => not_not.mp (Nat.find_min hx hj),le_of_not_gt fun h => ?_⟩
  exact he (hF.zero_test hk hw hL (by omega) hbound le_rfl h)

private theorem test_budget {b L N H : ℕ} (hb : 16 ≤ b) (hl : L ≤ H) (hn : N ≤ H) (hp : 0 < H) :
    let J := b+expense b L N+3
    J ≤ H*b^2 ∧ testCost b L H J b < H*b^8 := by
  intro J
  have hz : b ≤ b*H := Nat.le_mul_of_pos_right _ hp
  have he (j : ℕ) (h : j ≤ H) : expense b L j ≤ 10*b*H := calc
    _ ≤ 4*b*H + (6*b)*H := by unfold expense;gcongr;omega
    _ = _ := by ring
  have hj : J ≤ 12*b*H := by
    unfold J
    nlinarith only [he N hn,hz,hb]
  constructor
  · refine hj.trans ?_
    rw [mul_comm H,pow_two]
    gcongr
    omega
  have hh : b+(J+expense b L H) ≤ 23*b*H := by nlinarith only [he H le_rfl,hz,hj]
  have hu : 4*b*H+2*b*L ≤ 6*b*H*b := calc
    _ ≤ 4*b*H+2*b*H := by gcongr
    _ = 6*b*H := by ring
    _ ≤ _ := Nat.le_mul_of_pos_right _ (by omega)
  have ht : 29 < b^6 := (by decide : 29 < 16^6).trans_le (Nat.pow_le_pow_left hb 6)
  calc
    _ ≤ (23*b*H)*b+6*b*H*b := Nat.add_le_add (Nat.mul_le_mul_right b hh) hu
    _ = H*b^2*29 := by ring
    _ < H*b^2*b^6 := Nat.mul_lt_mul_of_pos_left ht (by positivity)
    _ = H*b^8 := by ring

set_option exponentiation.threshold 800 in
/-- This bound also applies at the largest possible stopping order. -/
private theorem separation_budget {b H : ℕ} (hb : 16 ≤ b) (hH : H ≤ (b^118+2)^6) :
    let n := b^8
    ((4*n:ℕ):ℝ)*Real.exp (-((b:ℝ)^800)) ≤
      Real.exp (-(16*((n:ℝ)*Real.log (4*n:ℕ))))^(H+1) := by
  intro n
  have hp : 0 < b := by omega
  have hc : 1 ≤ b^118 := one_le_pow₀ (by omega : 1 ≤ b)
  have hu : b^118+2 ≤ b^119 := by
    rw [show b^119 = b*b^118 from pow_succ' b 118]
    nlinarith only [hc,hb]
  have ht : H ≤ b^714 := by
    exact (hH.trans (Nat.pow_le_pow_left hu 6)).trans_eq (pow_mul b 119 6).symm
  have hT : H+1 ≤ b^715 := by
    rw [show b^715 = b*b^714 from pow_succ' b 714]
    nlinarith only [ht,hb,pow_pos hp 714]
  have hn : 0 < n := pow_pos hp _
  have hmono {i j : ℕ} (h : i ≤ j) : b^i ≤ b^j := Nat.pow_le_pow_right hp h
  have hf : 4*n+(H+1)*16*(n*(4*n)) ≤ b^800 := calc
    _ ≤ 4*b^731+b^715*16*(b^8*(4*b^8)) := by
      exact Nat.add_le_add (Nat.mul_le_mul_left _ (hmono (by decide : 8 ≤ 731)))
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hT))
    _ = 68*b^731 := by ring
    _ ≤ b^2*b^731 := Nat.mul_le_mul_right _ ((by decide : 68 ≤ 16^2).trans (Nat.pow_le_pow_left hb 2))
    _ ≤ _ := by rw [←pow_add];exact hmono (by decide)
  let M := ((4*n:ℕ):ℝ)
  have hm : 0 < M := by unfold M;positivity
  have hl : Real.log M ≤ M := by linarith only [Real.log_le_sub_one_of_pos hm]
  have he : M + ((H+1:ℕ):ℝ)*16*((n:ℝ)*Real.log M) ≤ (b:ℝ)^800 := calc
    _ ≤ M + ((H+1:ℕ):ℝ)*16*((n:ℝ)*M) := by gcongr
    _ ≤ _ := by unfold M;exact_mod_cast hf
  calc
    _ ≤ Real.exp M * Real.exp (-((b:ℝ)^800)) := by
      exact mul_le_mul_of_nonneg_right (by linarith only [Real.add_one_le_exp M]) (Real.exp_pos _).le
    _ ≤ _ := by
      rw [←Real.exp_add,←Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      change M + -((b:ℝ)^800) ≤ ((H+1:ℕ):ℝ)*(-(16*((n:ℝ)*Real.log M)))
      linarith only [he]

open Filter

/-- Uniform separation of the period from an algebraic slope, given
a bound on denominators, conjugates, field degree and analytic scale.
The threshold is independent of the curve and of the seed field. -/
theorem Curve.uniform_separation (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ b : ℕ in atTop, ∀ {K : Type} [Field K] [NumberField K]
      {F : Seed K b} {σ : K →+* ℂ} {D : Curve} {u : D.Center} {s : ℂ},
      F.Matches σ D u.z s → Module.finrank ℚ K ≤ b → ‖D.w‖ ≤ RatioLog.b b →
      (∀ p : ℂ, ‖p-D.tau‖ ≤ 2 → RayBounds D D u.z u.z 1 0 p ε b) →
      Real.exp (-((b:ℝ)^800)) < ‖s-D.tau‖ := by
  obtain ⟨A,hA,hjet⟩ := uniform_jet_bound ε hε
  obtain ⟨a,ha⟩ := exists_nat_ge A
  filter_upwards [eventually_ge_atTop 16,eventually_ge_atTop a,Parameters.initial_room 56]
    with b hb hab hsmall
  intro K _ _ F σ D u s hF hd hw hs
  let L := Parameters.degree 56 b
  let N := Parameters.order 56 b
  let n := b^8
  have hn : 1 ≤ n := one_le_pow₀ (by omega : 1 ≤ b)
  have hgain := le_gain hn
  let r := Real.exp (-(16*gain n))
  have hr' : r ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hgain,Nat.cast_nonneg (α:=ℝ) n])
  by_contra! hnear
  have hrad (H : ℕ) (hh : H ≤ (L+2)^6) : ((4*n:ℕ):ℝ)*‖s-D.tau‖ ≤ r^(H+1) :=
    (mul_le_mul_of_nonneg_left hnear (by positivity)).trans (separation_budget hb hh)
  have hshift : ((4*n:ℕ):ℝ)*‖s-D.tau‖ ≤ r := by simpa only [zero_add,pow_one] using hrad 0 (Nat.zero_le _)
  have hclose : ‖s-D.tau‖ ≤ 1/4 := by
    have he : (4:ℝ) ≤ (4*n:ℕ) := by exact_mod_cast (show 4 ≤ 4*n by omega)
    linarith only [mul_le_mul_of_nonneg_right he (norm_nonneg (s-D.tau)),hshift,hr']
  have hpos : 0 < s.im := by
    have he := neg_le_of_abs_le (Complex.abs_im_le_norm (s-D.tau))
    rw [Complex.sub_im] at he
    linarith only [he,hclose,(hs D.tau (by simp)).im₁]
  have hbnd (p : ℂ) (hp : ‖p‖ ≤ 1) : RayBounds D D u.z u.z 1 0 (s+p) ε b := by
    apply hs
    rw [show s+p-D.tau = (s-D.tau)+p by ring]
    linarith only [norm_add_le (s-D.tau) p,hclose,hp]
  obtain ⟨hL,hN,_⟩ := Parameters.kernel_room 56 (by omega : 2 ≤ b)
  change (L+1)*b^56 ≤ N at hL
  change 6*b*N < L^2 at hN
  have hsize : 2*L+2*(L+2)^6+6 ≤ 2^b := hsmall.1
  have hstop : L^2 ≤ (L+2)^6 :=
    (Nat.pow_le_pow_left (by omega : L ≤ L+2) 2).trans (Nat.pow_le_pow_right (by omega) (by decide))
  have hstart : N ≤ (L+2)^6 := (Nat.le_mul_of_pos_left N (by omega : 0 < 6*b)).trans (hN.le.trans hstop)
  let J := b+expense b L N+3
  obtain ⟨c,hc,H,hlo,hhi,hzero,hlower⟩ :=
    hF.first_ray hpos hd hw (show L*L ≤ 2^b by rw [←pow_two];omega)
      (by rwa [←pow_two]) hstart hsize
  have hh : (L+1)*n^7 ≤ H := by rw [show n^7 = b^56 from (pow_mul b 8 7).symm];exact hL.trans hlo
  have h₁ := (Nat.le_mul_of_pos_right (L+1) (pow_pos (show 0 < n by omega) 7)).trans hh
  obtain ⟨hj,ht⟩ := test_budget hb (by omega : L ≤ H) hlo (by omega)
  have hJ : (J:ℝ) ≤ (H:ℝ)*(b:ℝ)^2 := by exact_mod_cast hj
  obtain ⟨hab',hout,hin⟩ := Parameters.margins hb hA (ha.trans (Nat.cast_le.mpr hab)) hJ le_rfl hh
  have hu := hjet c hn (Nat.cast_nonneg (α:=ℝ) J) hc hbnd (by simp) hzero
    hab' hout hin hshift (.inr (hrad H hhi))
  let T := testCost b L H J b
  have ht' : (T:ℝ) < H*gain n := calc
    _ < (H:ℝ)*n := by exact_mod_cast ht
    _ ≤ _ := mul_le_mul_of_nonneg_left hgain (Nat.cast_nonneg _)
  have he : RatioLog.b T ≤ Real.exp T := by
    rw [RatioLog.b,←mul_one (T:ℝ),Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith only [Real.add_one_le_exp 1]) _
  have hlt : Real.exp T * Real.exp (-((H:ℝ)*gain n)) < 1 := by
    rw [←Real.exp_add,Real.exp_lt_one_iff]
    linarith only [ht']
  exact hlt.not_ge (hlower.trans (mul_le_mul he hu (norm_nonneg _) (Real.exp_pos _).le))

end
end ZilberPink.Schneider

/-!
## Separation in terms of the height of the elliptic parameter

The degree and size bounds on the approximant are the ones
obtained from the first nonzero polynomial in the slope.
-/

namespace ZilberPink.Schneider

open Filter Legendre Legendre.CM Precision
noncomputable section

private theorem Seed.Matches.enlarge {K : Type} [Field K] {m n : ℕ} {F : Seed K m}
    {σ : K →+* ℂ} {D : Curve} {u β : ℂ} (h : F.Matches σ D u β) (hm : m ≤ n) :
    ∃ T : Seed K n, T.Matches σ D u β := by
  have ht : 2^m ≤ 2^n := Nat.pow_le_pow_right (by decide) hm
  exact ⟨⟨F.a,F.d,F.x,F.y,F.h,F.b,F.a_pos,F.d_pos,F.a_le.trans ht,F.d_le.trans ht,
    F.hx.mono hm,F.hy.mono hm,F.hh.mono hm,F.hb.mono hm⟩,h⟩

/-- The exponent is absolute. Only the threshold on the size
parameter depends on the prescribed clearance. -/
theorem Curve.uniform_algebraic_separation :
    ∃ e : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ b : ℕ in atTop,
      ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (x : K) (D : Curve) (u : D.Center),
      (x:ℂ) = Delta.J D.tau → D.Normalized → parameterCost x ≤ b →
      D.xFn u.z ∈ ({0,1,2,3} : Set ℂ) →
      (∀ s : ℂ, ‖s-D.tau‖ ≤ 2 → RayBounds D D u.z u.z 1 0 s ε b) →
      ∀ β (d : ℕ), (d:ℝ) ≤ 2048*Module.finrank ℚ Gaussian.field*(b:ℝ)^4 →
      RatioLog.Bounded β d d → Real.exp (-((b:ℝ)^e)) < ‖β-D.tau‖ := by
  obtain ⟨k,hk⟩ := arithmetic_seed
  refine ⟨(5*k+2)*800,fun ε hε => ?_⟩
  obtain ⟨a,ha⟩ := eventually_atTop.mp (uniform_separation ε hε)
  filter_upwards [eventually_ge_atTop a,eventually_ge_atTop (2048*Module.finrank ℚ Gaussian.field+2)]
    with b hab hb
  intro K _ x D u hx hD hc hu hs β d hd hβ
  obtain ⟨F,hF,m,T,hm,hm',ht⟩ := hk K x D u.z β d hD hx u.regular hu hβ
  have hb₀ : 2 ≤ b := by omega
  have hb' : 2048*(Module.finrank ℚ Gaussian.field:ℝ)+2 ≤ b := by exact_mod_cast hb
  have hb'' : (2:ℝ) ≤ b := by exact_mod_cast hb₀
  let q := b^(5*k+2)
  have he : 2*b ≤ q :=
    (show 2*b ≤ b^2 by rw [pow_two];exact Nat.mul_le_mul_right b hb₀).trans
      (Nat.pow_le_pow_right (by omega) (by omega))
  have hq : b ≤ q := by omega
  have hpow : parameterCost x + d + 2 ≤ (b:ℝ)^5 := by
    have h : (b:ℝ) ≤ (b:ℝ)^4 := by
      simpa only [pow_one] using pow_le_pow_right₀ (by linarith : (1:ℝ) ≤ b) (by decide : 1 ≤ 4)
    rw [pow_succ']
    linarith only [hc,hd,h,hb'',mul_le_mul_of_nonneg_right hb' (show 0 ≤ (b:ℝ)^4 by positivity)]
  have hm'' : m ≤ q := by
    have hp : 0 ≤ parameterCost x+d+2 := by linarith [one_le_parameterCost x,Nat.cast_nonneg (α:=ℝ) d]
    have h := hm'.trans (pow_le_pow_left₀ hp hpow k)
    rw [←pow_mul] at h
    exact (show m ≤ b^(5*k) by exact_mod_cast h).trans (Nat.pow_le_pow_right (by omega) (by omega))
  obtain ⟨U,hU⟩ := ht.enlarge hm''
  have hw : ‖D.w‖ ≤ RatioLog.b q := calc
    _ ≤ Real.exp b := (Real.log_le_iff_le_exp (norm_pos_iff.mpr D.hw)).mp
      ((le_max_right ..).trans (hs D.tau (by simp)).scale₁)
    _ ≤ RatioLog.b (2*b) := by
      rw [←mul_one (b:ℝ),Real.exp_nat_mul,RatioLog.b,pow_mul]
      exact pow_le_pow_left₀ (by positivity) (by linarith [Real.exp_one_lt_three]) _
    _ ≤ RatioLog.b q := RatioLog.b_mono he
  have hr := ha q (hab.trans hq) hU (hm.trans hm'') hw
    (fun s h => (hs s h).mono (Nat.cast_le.mpr hq))
  rw [pow_mul,←Nat.cast_pow]
  exact hr

end
end ZilberPink.Schneider
