import ZilberPink.RatioLogCusp
import ZilberPink.CuspBranchesPrincipal

/-!
# Algebraic slopes of nonunit modulus at a dominant cusp
-/

namespace ZilberPink.Legendre.CuspGeneral

open Filter CM Delta Set CuspBalance CuspBranches RatioLog
open scoped Topology
noncomputable section

open UpperHalfPlane ModularGroup

private theorem exp_diff {x y a : ℝ} (h : y ≤ x) (ha : 1 ≤ a) (hb : 1 ≤ a*(x-y)) :
    Real.exp x ≤ 2*a*(Real.exp x - Real.exp y) := by
  have h₀ : 0 ≤ Real.exp x - Real.exp y := sub_nonneg.mpr (Real.exp_le_exp.mpr h)
  have ht := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (x-y)) (Real.exp_pos y).le
  rw [Real.exp_sub,div_mul_cancel₀ _ (Real.exp_ne_zero y)] at ht
  have h₁ := mul_le_mul_of_nonneg_left ht (show 0 ≤ a by linarith)
  have h₂ := mul_le_mul_of_nonneg_right hb (Real.exp_pos y).le
  have h₃ := mul_le_mul_of_nonneg_right ha h₀
  linarith only [h₁,h₂,h₃]

theorem exp_bound {x y K : ℝ} (hK : 1 ≤ K) (h : 1 ≤ K*|x-y|) :
    max (Real.exp x) (Real.exp y) ≤ 2*K*|Real.exp x - Real.exp y| := by
  wlog he : y ≤ x generalizing x y
  · rw [max_comm,abs_sub_comm]
    exact this (by rwa [abs_sub_comm]) (le_of_not_ge he)
  have hh := Real.exp_le_exp.mpr he
  rw [abs_of_nonneg (sub_nonneg.mpr he)] at h
  rw [max_eq_left hh,abs_of_nonneg (sub_nonneg.mpr hh)]
  exact exp_diff he hK h

theorem denominator {z : ℍ} {m : ℕ} (hz : (z:ℂ) ∈ Points m) (hf : z ∈ fd) :
    ∃ a : ℕ, 0 < a ∧ a ≤ m+1 ∧ 2*z.im = Real.sqrt m / a := by
  obtain ⟨a,b,c,h⟩ := hz
  lift a to ℕ using h.pos.le
  have ha : 0 < a := by exact_mod_cast h.pos
  have hw : 1 ≤ 2*z.im := by nlinarith [three_le_four_mul_im_sq_of_mem_fd hf,z.im_pos]
  have hs : 2*z.im*a = Real.sqrt m := by
    rw [h.sqrt_eq]
    push_cast
    change 2*z.im*a = 2*(a:ℝ)*z.im
    ring
  refine ⟨a,ha,?_,(eq_div_iff (Nat.cast_ne_zero.mpr ha.ne')).mpr hs⟩
  have hl : (a:ℝ) ≤ Real.sqrt m := hs ▸ le_mul_of_one_le_left (by positivity) hw
  have hu : Real.sqrt (m:ℝ) ≤ (m:ℝ)+1 := by nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) m)]
  exact_mod_cast hl.trans hu

theorem exp_order (d e : ℕ) {U : ℝ} (hU : 0 < U) (hne : U ≠ 1) (halg : IsAlgebraic ℚ (U:ℂ)) :
    ∀ᶠ n : ℕ in atTop, ∀ m ≤ n, ∀ z : ℍ, (z:ℂ) ∈ Points m → z ∈ fd →
      let X := Real.exp (Real.pi*Real.sqrt n)^d
      let Y := U * Real.exp (2*Real.pi*z.im)^e
      max X Y ≤ 2*rate n*|X-Y| := by
  filter_upwards [separation_approximant d e hU hne halg] with n hn m hm z hz hf
  obtain ⟨a,ha,hb,he⟩ := denominator hz hf
  have h := hn m hm a ha (by omega)
  rw [mul_div_assoc,← he] at h
  have hh := exp_bound (rate_one n) h
  rw [show Real.pi*d*Real.sqrt n = d*(Real.pi*Real.sqrt n) by ring,
    show Real.pi*((e:ℝ)*(2*z.im)) = e*(2*Real.pi*z.im) by ring,
    Real.exp_add,Real.exp_log hU,Real.exp_nat_mul,Real.exp_nat_mul] at hh
  exact hh

theorem estimate :
    ∃ C : ℝ, 0 ≤ C ∧ (∀ z : ℍ, z ∈ fd → |‖J z+768‖ - Real.exp (2*Real.pi*z.im)| ≤ C) ∧
      ∀ᶠ n : ℕ in atTop, |‖modulus n‖ - Real.exp (Real.pi*Real.sqrt n)| ≤ C := by
  obtain ⟨C,hC,hc,hp⟩ := estimate_domain 768
  obtain ⟨D,hD,hd⟩ := estimate_cusp 768
  have hu : Tendsto (fun z : ℍ => (z:ℂ)) atImInfty cusp := tendsto_comap_iff.mpr tendsto_comap
  obtain ⟨Y,hY⟩ := (atImInfty_mem _).mp (hu.eventually hd)
  let B := max C (max D (Real.exp (2*Real.pi*Y)))
  have h₁ : C ≤ B := le_max_left _ _
  have h₂ : D ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have h₃ : Real.exp (2*Real.pi*Y) ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨B,hC.trans h₁,fun z hz => ?_,hp.mono fun _ h => h.trans h₁⟩
  rcases le_total Y z.im with h | h
  · exact (hY z h).trans h₂
  have he : Real.exp (2*Real.pi*z.im) ≤ Real.exp (2*Real.pi*Y) := by gcongr
  have hr := hc z hz
  exact abs_le.mpr ⟨by linarith [norm_nonneg (J z+768)],by linarith⟩

theorem scale_eq {d e : ℕ} (hd : 0 < d) (he : 0 < e) (n : ℕ) (y : ℝ) :
    ∃ t : ℝ, scale e n ≤ t ∧ max (Real.exp (Real.pi*Real.sqrt n)^d) (Real.exp (Real.pi*y)^e) = t^(d*e) := by
  let X := scale e n
  let Y := Real.exp (Real.pi*y / d)
  have hx : Real.exp (Real.pi*Real.sqrt n)^d = X^(d*e) := by rw [Nat.mul_comm d e,pow_mul,scale_pow he]
  have hy : Real.exp (Real.pi*y)^e = Y^(d*e) := by
    rw [pow_mul]
    unfold Y
    rw [← Real.exp_nat_mul (Real.pi*y / d)]
    rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hd.ne')]
  rw [hx,hy]
  rcases le_total X Y with h | h
  · exact ⟨Y,h,max_eq_right (pow_le_pow_left₀ (Real.exp_pos _).le h _)⟩
  exact ⟨X,le_rfl,max_eq_left (pow_le_pow_left₀ (Real.exp_pos _).le h _)⟩

theorem scale_gain {e : ℕ} (he : 0 < e) (C : ℝ) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, C*rate n^k < scale e n := by
  filter_upwards [exp_gain (by positivity : 0 < Real.pi / e) C k] with n hn
  simpa only [scale,div_mul_eq_mul_div] using hn

end
end ZilberPink.Legendre.CuspGeneral
