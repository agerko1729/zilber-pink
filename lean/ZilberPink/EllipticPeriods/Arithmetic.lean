import ZilberPink.EllipticPeriods.Trajectory
import ZilberPink.SchneiderMargins

namespace ZilberPink.Schneider.ExpPeriod

open Filter Set RatioLog
open scoped Topology
noncomputable section

open IntermediateField

private theorem eventually_sized {K : Type} [Field K] [NumberField K] {u : K} (h : IsIntegral ℤ u) :
    ∀ᶠ m : ℕ in atTop, Sized u m := by
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).eventually
    (eventually_ge_atTop (Height.mulHeight₁ u))] with m hm
  exact ⟨h,fun σ => (HeightBox.norm_embedding_le_mulHeight₁ σ _).trans hm⟩

private theorem shared {K : Type} [Field K] [NumberField K] (x y z : K) :
    ∃ a : ℕ, 0 < a ∧ IsIntegral ℤ ((a:K)*x) ∧ IsIntegral ℤ ((a:K)*y) ∧ IsIntegral ℤ ((a:K)^2*z) := by
  obtain ⟨p,hp,_,hx⟩ := ProjectiveHeight.exists_denominator x
  obtain ⟨q,hq,_,hy⟩ := ProjectiveHeight.exists_denominator y
  obtain ⟨r,hr,_,hz⟩ := ProjectiveHeight.exists_denominator z
  have h (i : ℕ) : IsIntegral ℤ (i:K) := (integralClosure ℤ K).natCast_mem _
  refine ⟨p*q*r,by positivity,?_,?_,?_⟩
  · convert (h (q*r)).mul hx using 1
    push_cast
    ring
  · convert (h (p*r)).mul hy using 1
    push_cast
    ring
  convert (h (p^2*q^2*r)).mul hz using 1
  push_cast
  ring

private theorem fixed_field {x y z : ℂ} (hx : IsAlgebraic ℚ x) (hy : IsAlgebraic ℚ y) (hz : IsAlgebraic ℚ z) :
    ∃ (K : IntermediateField ℚ ℂ) (_ : NumberField K), x ∈ K ∧ y ∈ K ∧ z ∈ K := by
  let X := ℚ⟮x⟯
  let Y := ℚ⟮y⟯
  let Z := ℚ⟮z⟯
  have : FiniteDimensional ℚ X := adjoin.finiteDimensional hx.isIntegral
  have : FiniteDimensional ℚ Y := adjoin.finiteDimensional hy.isIntegral
  have : FiniteDimensional ℚ Z := adjoin.finiteDimensional hz.isIntegral
  let K := X ⊔ Y ⊔ Z
  have : NumberField K := NumberField.of_module_finite ℚ K
  exact ⟨K,inferInstance,(show X ≤ K from le_sup_left.trans le_sup_left) (mem_adjoin_simple_self ℚ x),
    (show Y ≤ K from le_sup_right.trans le_sup_left) (mem_adjoin_simple_self ℚ y),
    (show Z ≤ K from le_sup_right) (mem_adjoin_simple_self ℚ z)⟩

def Matches {K : Type} [Field K] {m : ℕ} (F : Seed K m) (σ : K →+* ℂ) (A : Germ) (β : ℂ) : Prop :=
  σ F.x = F.a*A.x 0 ∧ σ F.y = F.a*A.y 0 ∧ σ F.h = (F.a:ℂ)^2*A.h ∧ σ F.b = F.d*β

theorem Germ.fields (A : Germ) :
    ∀ᶠ m : ℕ in atTop, ∀ β, Bounded β m m →
      ∃ (K : IntermediateField ℚ ℂ) (_ : NumberField K) (F : Seed K m),
        Module.finrank ℚ K ≤ m^2 ∧ Matches F (algebraMap K ℂ) A β := by
  have hg : IsAlgebraic ℚ A.h := by
    rw [Germ.h,div_eq_mul_inv]
    exact A.alg_g.neg.mul (show IsIntegral ℚ (2:ℂ) from (integralClosure ℚ ℂ).natCast_mem 2).isAlgebraic.inv
  have hx : IsAlgebraic ℚ (A.x 0) := by simpa [Germ.x] using A.alg_x
  have hy : IsAlgebraic ℚ (A.y 0) := by simpa [Germ.y] using A.alg_y
  obtain ⟨K,hK,hx,hy,hz⟩ := fixed_field hx hy hg
  letI := hK
  let x : K := ⟨_,hx⟩
  let y : K := ⟨_,hy⟩
  let z : K := ⟨_,hz⟩
  obtain ⟨a,ha,h₁,h₂,h₃⟩ := shared x y z
  filter_upwards [eventually_sized h₁,eventually_sized h₂,eventually_sized h₃,eventually_ge_atTop a,
    eventually_ge_atTop (Module.finrank ℚ K)]
    with m h₁ h₂ h₃ hA hK' β hβ
  obtain ⟨E,hE,v,hv,he,t,ht,ht',ht''⟩ := hβ
  letI := hE
  let L := K ⊔ E
  have : NumberField L := NumberField.of_module_finite ℚ L
  let f := (IntermediateField.inclusion (show K ≤ L from le_sup_left)).toRingHom
  let g := (IntermediateField.inclusion (show E ≤ L from le_sup_right)).toRingHom
  let F : Seed L m := ⟨a,t,_,_,_,_,ha,ht,hA.trans (Nat.lt_two_pow_self.le),ht',
    h₁.map f,h₂.map f,h₃.map f,ht''.map g⟩
  refine ⟨L,inferInstance,F,(finrank_sup_le K E).trans (by rw [pow_two]; exact Nat.mul_le_mul hK' he),rfl,rfl,rfl,?_⟩
  change (t:ℂ)*(v:ℂ) = t*β
  rw [hv]

end
end ZilberPink.Schneider.ExpPeriod

namespace ZilberPink.Schneider.ExpPeriod

open Filter Set RatioLog CauchyJet
open scoped Topology
noncomputable section

variable {K : Type} [Field K] {m L : ℕ} {D : Germ} {β : ℂ}
    {F : Seed K m} {σ : K →+* ℂ} (h : Matches F σ D β)

def factor (F : Seed K m) (L r : ℕ) :=
  ((F.a:ℂ)*F.d)^r * ((F.a:ℂ)^(2*L)*(r.factorial:ℂ))

theorem factor_ne (F : Seed K m) (L r : ℕ) : factor F L r ≠ 0 := by
  unfold factor
  have ha : (F.a:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr F.a_pos.ne'
  exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero ha (Nat.cast_ne_zero.mpr F.d_pos.ne')))
    (mul_ne_zero (pow_ne_zero _ ha) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))

theorem factor_bound (F : Seed K m) (L : ℕ) {r : ℕ} (hr : r ≤ 2^m) :
    ‖factor F L r‖ ≤ RatioLog.b (4*m*r+2*m*L) := by
  have ha : (F.a:ℝ) ≤ RatioLog.b m := by unfold RatioLog.b; exact_mod_cast F.a_le
  have hd : (F.d:ℝ) ≤ RatioLog.b m := by unfold RatioLog.b; exact_mod_cast F.d_le
  have hb : (r.factorial:ℝ) ≤ RatioLog.b m ^ r := by
    unfold RatioLog.b
    exact_mod_cast (Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left hr r)
  have hp := b_pos m
  have hw : 1 ≤ RatioLog.b m := one_le_pow₀ (by norm_num)
  calc
    _ = ((F.a:ℝ)*F.d*1)^r *((F.a:ℝ)^(2*L)*r.factorial) := by
      simp only [factor,norm_mul,norm_pow,Complex.norm_natCast,mul_one]
    _ ≤ (RatioLog.b m * RatioLog.b m * RatioLog.b m)^r * (RatioLog.b m^(2*L) * RatioLog.b m^r) := by gcongr
    _ = _ := by
      simp only [← b_add,← b_mul]
      congr 1
      ring

include h

theorem Matches.realization (c : Grid L → ℤ) (r : ℕ) :
    σ (test F c r) = factor F L r * coefficient (D.signal c β) r := by
  have ha : (F.a:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr F.a_pos.ne'
  have hd : (F.d:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr F.d_pos.ne'
  have he := D.iterate F.a F.d β c ha hd r
  simp only [Germ.trajectory,Germ.Xf,Germ.Yf,mul_zero,Complex.exp_zero,mul_one] at he
  rw [test,map_row,map_natCast,map_natCast,h.1,h.2.1,h.2.2.1,h.2.2.2,he,factor,coefficient,smul_eq_mul]
  have hr : (r.factorial:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  simp only [mul_assoc,mul_inv_cancel_left₀ hr]

theorem Matches.vanish {c : Grid L → ℤ} {r : ℕ} (he : test F c r = 0) : coefficient (D.signal c β) r = 0 := by
  have hh := h.realization c r
  rw [he,map_zero] at hh
  exact (mul_eq_zero.mp hh.symm).resolve_left (factor_ne F L r)

theorem Matches.zero_test [NumberField K] {k H A r : ℕ} {c : Grid L → ℤ}
    (hk : Module.finrank ℚ K ≤ k)
    (hL : L*L ≤ 2^m) (hN : 2*L+2*r+6 ≤ 2^m) (hc : ∀ i, |c i| ≤ 2^H)
    (ha : testCost m L r H k ≤ A) (he : RatioLog.b A*‖coefficient (D.signal c β) r‖ < 1) :
    coefficient (D.signal c β) r = 0 := by
  apply h.vanish
  apply (test_bound F hc hL hN le_rfl).eq_zero σ
  rw [h.realization,norm_mul,← mul_assoc]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) he
  refine le_trans ?_ (b_mono ha)
  rw [testCost,b_add]
  exact mul_le_mul (b_mono (Nat.mul_le_mul_left _ hk)) (factor_bound F L (by omega))
    (norm_nonneg _) (b_pos _).le

end
end ZilberPink.Schneider.ExpPeriod

namespace ZilberPink.Schneider.ExpPeriod

open Filter Set RatioLog
open scoped Topology
noncomputable section

theorem Matches.enlarge {K : Type} [Field K] {m n : ℕ} {F : Seed K m}
    {σ : K →+* ℂ} {D : Germ} {β : ℂ} (h : Matches F σ D β) (hm : m ≤ n) :
    ∃ F' : Seed K n, Matches F' σ D β := by
  have hp : 2^m ≤ 2^n := Nat.pow_le_pow_right (by decide) hm
  exact ⟨⟨F.a,F.d,F.x,F.y,F.h,F.b,F.a_pos,F.d_pos,F.a_le.trans hp,F.d_le.trans hp,
    F.hx.mono hm,F.hy.mono hm,F.hh.mono hm,F.hb.mono hm⟩,h⟩

theorem cube_scales : ∀ᶠ m : ℕ in atTop, Scales (m^3) (m^2) := by
  obtain ⟨n,hn⟩ := eventually_atTop.mp (eventually_scales 0)
  filter_upwards [eventually_ge_atTop n,eventually_ge_atTop 7000] with m hm h
  have hi : m ≤ m^3 := Nat.le_self_pow (by decide) m
  refine ⟨?_,(hn _ (hm.trans hi)).power⟩
  have ht : 1 ≤ m^2 := one_le_pow₀ (by omega)
  nlinarith only [Nat.mul_le_mul_right (m^2) h,ht]

end
end ZilberPink.Schneider.ExpPeriod
