import ZilberPink.CuspBranchesGap
import ZilberPink.CuspBranchesExp

/-!
# A relative power gap in the modular invariant

At a dominant conjugate this holds simultaneously for any finite
list of positive orders, outside matches of bounded determinant.
-/

namespace ZilberPink.Legendre.CuspBranches

open Filter CM Delta Set CuspBalance
open scoped Topology
noncomputable section

open UpperHalfPlane ModularGroup

private theorem estimate :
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

private theorem height_le {m n : ℕ} (hm : m ≤ n) {z : ℂ} (hz : z ∈ Points m) : 2*z.im ≤ Real.sqrt n := by
  obtain ⟨a,b,c,h⟩ := hz
  refine le_trans ?_ (Real.sqrt_le_sqrt (Nat.cast_le.mpr hm))
  rw [h.sqrt_eq]
  have ha : 1 ≤ (a:ℝ) := by exact_mod_cast (show 1 ≤ a by have := h.pos; omega)
  nlinarith only [ha,h.upper]

private theorem scale_eq {d e : ℕ} (hd : 0 < d) (he : 0 < e) (n : ℕ) (y : ℝ) :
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

private theorem exp_bound {d e m n : ℕ} (hd : 0 < d) (he : 0 < e) (hn : 2 ≤ n) (hm : m ≤ n) {z : ℂ}
    (hz : z ∈ Points m) (h : ¬ Matched (budget d e) (modulus n) (J z+768)) :
    let X := Real.exp (Real.pi*Real.sqrt n)
    let Y := Real.exp (2*Real.pi*z.im)
    max (X^d) (Y^e) ≤ 4*(2*(e:ℝ))^2*((d:ℝ)+e)*n*|X^d - Y^e| := by
  have hu := points_upper hz
  let x := (d:ℝ)*Real.sqrt n
  let y := (e:ℝ)*(2*z.im)
  let M := ((d:ℝ)+e)*n
  have hk : 1 ≤ (2*(e:ℝ))^2 := by exact_mod_cast (show 1 ≤ (2*e)^2 from pow_pos (show 0 < 2*e by omega) 2)
  have hM : 1 ≤ M := by unfold M; exact_mod_cast (show 1 ≤ (d+e)*n from mul_pos (show 0 < d+e by omega) (show 0 < n by omega))
  have hs : Real.sqrt (n:ℝ) ≤ n := by
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast one_le_two.trans hn
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) n)]
  have hx : x ≤ M := mul_le_mul (le_add_of_nonneg_right (by positivity)) hs (by positivity) (by positivity)
  have hy : y ≤ M := mul_le_mul (le_add_of_nonneg_left (by positivity)) ((height_le hm hz).trans hs)
    (by positivity) (by positivity)
  have hg : 1 ≤ (2*(e:ℝ))^2 * |x^2-y^2| := by
    unfold x
    rw [mul_pow (d:ℝ),Real.sq_sqrt (by positivity)]
    exact squared_gap hd he hn hm hz h
  have hh := exp_squares hk hM (show 0 ≤ x by positivity) (show 0 ≤ y by positivity) hx hy hg
  have hx' : Real.exp (Real.pi*x) = Real.exp (Real.pi*Real.sqrt n)^d := by
    unfold x
    rw [mul_left_comm,Real.exp_nat_mul]
  have hy' : Real.exp (Real.pi*y) = Real.exp (2*Real.pi*z.im)^e := by
    unfold y
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [hx',hy'] at hh
  simpa only [M,mul_assoc] using hh

theorem principal_gap {d e : ℕ} (hd : 0 < d) (he : 0 < e) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, ∀ m ≤ n, ∀ z ∈ Points m,
      ¬ Matched (budget d e) (modulus n) (J z+768) →
      max (‖modulus n‖^d) (‖J z+768‖^e) ≤ K*n*|‖modulus n‖^d - ‖J z+768‖^e| := by
  let K := 4*(2*(e:ℝ))^2*((d:ℝ)+e)
  have hK : 1 ≤ K := by unfold K; exact_mod_cast (show 1 ≤ 4*(2*e)^2*(d+e) from (show 0 < 4*(2*e)^2*(d+e) by positivity))
  obtain ⟨D,hD,hfd,hpr⟩ := estimate
  refine ⟨4*K,by positivity,?_⟩
  filter_upwards [hpr,scale_large he (4*K*(loss D d + loss D e)),scale_large he D,eventually_ge_atTop 2]
    with n hx ha hD' hn m hm z hz h
  let w : ℍ := ⟨z,points_upper hz⟩
  obtain ⟨g,hg⟩ := exists_smul_mem_fd w
  let u := g • w
  have hj : J u = J z := modular_J.action g w
  have hu : (u:ℂ) ∈ Points m := by rw [show (u:ℂ) = frac g z from (frac_smul g w).symm]; exact points_frac hz g
  rw [← hj] at h ⊢
  obtain ⟨t,ht,heq⟩ := scale_eq hd he n (2*u.im)
  rw [show Real.pi*(2*u.im) = 2*Real.pi*u.im by ring] at heq
  have h₁ : 1 ≤ t := (Real.one_le_exp (by positivity)).trans ht
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast one_le_two.trans hn
  have h₂ : D ≤ t := ((le_mul_of_one_le_right hD hn').trans hD'.le).trans ht
  have h₃ : 4*(K*n)*(loss D d + loss D e) ≤ t := by linarith only [ha,ht]
  rw [mul_assoc 4 K]
  exact power_gap hd he h₁ hD h₂ (norm_nonneg _) (norm_nonneg _) (Real.exp_pos _).le (Real.exp_pos _).le
    hx (hfd u hg) heq (one_le_mul_of_one_le_of_one_le hK hn') (exp_bound hd he hn hm hu h) h₃

end
end ZilberPink.Legendre.CuspBranches
