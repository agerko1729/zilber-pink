import ZilberPink.BoundaryMatch.CuspRatios

/-!
# Periods at a cusp and the equations of Hecke correspondences
-/

/-!
## Integral Möbius transformations between two cusp lifts
-/

namespace ZilberPink.Legendre.CM.TripleCusp
open Coordinates.UpperCharts
open private lattice_gap from ZilberPink.PlaneCurves.Separation
open private real_bound from ZilberPink.BoundaryMatch.CuspRatios
noncomputable section

def Strip (w : ℂ) : Prop := 1 ≤ w.im ∧ |w.re| ≤ 1

variable {x y : ℂ} {A : MatZ} {N : ℕ}

structure Lift (x y : ℂ) (N : ℕ) (A : MatZ) : Prop where
  left : Strip x
  right : Strip y
  pos : 0 < N
  det : A.det = N
  eq : frac A x = y

namespace Lift
variable (h : Lift x y N A)
include h

theorem det_pos : 0 < A.det := by rw [h.det]; exact_mod_cast h.pos
theorem row_eq : row A x 0 = y * row A x 1 :=
  (div_eq_iff (row_ne h.det_pos (zero_lt_one.trans_le h.left.1))).mp h.eq

/-- Their product is the determinant. Each factor has norm at least one. -/
theorem bounds : ‖(A 0 0:ℂ)-y*A 1 0‖ ≤ N ∧ ‖row A x 1‖ ≤ N := by
  have he : ((A 0 0:ℂ)-y*A 1 0)*row A x 1 = N := by
    have hz := h.row_eq
    rw [← Int.cast_natCast, ← h.det, Matrix.det_fin_two]
    unfold row at *
    push_cast
    linear_combination (A 1 0 : ℂ)*hz
  have hn : (N:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr h.pos.ne'
  have hl : 1 ≤ ‖row A x 1‖ := by
    have hr := lattice_gap (zero_lt_one.trans_le h.left.1) _ _ (right_ne_zero_of_mul (he ▸ hn))
    rwa [min_eq_left h.left.1] at hr
  have hr : 1 ≤ ‖(A 0 0:ℂ)-y*A 1 0‖ := by
    have ht : ((-A 1 0:ℤ):ℂ)*y+A 0 0 = (A 0 0:ℂ)-y*A 1 0 := by push_cast; ring
    have hv := lattice_gap (zero_lt_one.trans_le h.right.1) _ _ (ht.symm ▸ left_ne_zero_of_mul (he ▸ hn))
    rwa [ht, min_eq_left h.right.1] at hv
  replace he := congrArg norm he
  rw [norm_mul, Complex.norm_natCast] at he
  exact ⟨(le_mul_of_one_le_right (norm_nonneg _) hl).trans_eq he,
    (le_mul_of_one_le_left (norm_nonneg _) hr).trans_eq he⟩

theorem matrix (i j : Fin 2) : |(A i j : ℝ)| ≤ 5*(N : ℝ)^2 := by
  have hN : 1 ≤ (N:ℝ) := Nat.one_le_cast.mpr h.pos
  have hc : |(A 1 0:ℝ)| ≤ N := by
    have ht := (Complex.abs_im_le_norm (row A x 1)).trans h.bounds.2
    simp only [row, Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul,
      add_zero, abs_mul, abs_of_pos (zero_lt_one.trans_le h.left.1)] at ht
    exact (le_mul_of_one_le_right (abs_nonneg _) h.left.1).trans ht
  have ha : |(A 0 0:ℝ)| ≤ 2*N := by
    rw [two_mul]
    exact (real_bound _ _ h.right.2).trans (add_le_add h.bounds.1 hc)
  have hd : |(A 1 1:ℝ)| ≤ 2*N := by
    have ht := real_bound (A 1 1) (-A 1 0) h.left.2
    have he : (A 1 1:ℂ)-x*(-A 1 0:ℤ) = row A x 1 := by unfold row; push_cast; ring
    rw [he, Int.cast_neg, abs_neg] at ht
    rw [two_mul]
    exact ht.trans (add_le_add h.bounds.2 hc)
  have hb : |(A 0 1:ℝ)| ≤ 5*(N:ℝ)^2 := by
    by_cases hz : A 1 0 = 0
    · have ht := congrArg Complex.re h.row_eq
      simp [row, hz, Complex.mul_re] at ht
      rw [show (A 0 1:ℝ) = y.re*(A 1 1:ℝ) - (A 0 0:ℝ)*x.re by linarith only [ht]]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul]
      have hh := mul_le_of_le_one_left (abs_nonneg (A 1 1:ℝ)) h.right.2
      have hj := mul_le_of_le_one_right (abs_nonneg (A 0 0:ℝ)) h.left.2
      nlinarith only [hh,hj,hd,ha,hN]
    have ht := congrArg (fun u : ℤ => (u:ℝ)) h.det
    simp only [Matrix.det_fin_two, Int.cast_sub, Int.cast_mul, Int.cast_natCast] at ht
    have hl : 1 ≤ |(A 1 0:ℝ)| := by exact_mod_cast Int.one_le_abs hz
    refine (le_mul_of_one_le_right (abs_nonneg _) hl).trans ?_
    rw [← abs_mul, show (A 0 1:ℝ)*(A 1 0:ℝ) = (A 0 0:ℝ)*A 1 1-N by linarith only [ht]]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (show 0 ≤ (N:ℝ) by positivity)]
    nlinarith only [hN, mul_le_mul ha hd (abs_nonneg _) (by positivity)]
  have hle : 2*(N:ℝ) ≤ 5*N^2 := by nlinarith only [hN]
  fin_cases i <;> fin_cases j
  · exact ha.trans hle
  · exact hb
  · exact hc.trans (by linarith only [hle,hN])
  · exact hd.trans hle

theorem near {u : ℂ} (hu : 1/2 ≤ u.im) : ‖frac A u - y‖ ≤ 2*N*‖u-x‖ := by
  have hp : 0 < u.im := by linarith
  have hn := row_ne h.det_pos hp
  have hl : 1/2 ≤ ‖row A u 1‖ := (le_min (by norm_num) hu).trans (lattice_gap hp _ _ hn)
  have he : row A u 0 - row A u 1 * y = ((A 0 0:ℂ)-y*A 1 0)*(u-x) := by
    have hz := h.row_eq
    unfold row at *
    linear_combination hz
  rw [frac, div_sub' hn, he, norm_div, norm_mul, div_le_iff₀ (norm_pos_iff.mpr hn)]
  calc
    _ ≤ (N:ℝ)*‖u-x‖ := mul_le_mul_of_nonneg_right h.bounds.1 (norm_nonneg _)
    _ = 2*N*‖u-x‖*(1/2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hl (by positivity)

end Lift
end
end ZilberPink.Legendre.CM.TripleCusp

/-!
## Approximating the starting period by a root of bounded height
-/

namespace ZilberPink.Legendre.CM.TripleCusp
open Coordinates.UpperCharts
open private lattice_gap from ZilberPink.PlaneCurves.Separation
open private affine_match from ZilberPink.BoundaryMatch.CuspGap
noncomputable section

private def quad (a b c : ℤ) (z : ℂ) := a*z^2+b*z+c

private theorem near_root {a b c : ℤ} (ha : a ≠ 0) (x : ℂ) :
    ∃ u : ℂ, quad a b c u = 0 ∧ ‖u-x‖^2 ≤ ‖quad a b c x‖ := by
  have h : (a : ℂ) ≠ 0 := Int.cast_ne_zero.mpr ha
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq ((b:ℂ)^2-4*a*c) (by decide : 0 < 2)
  let u := (-b+s)/(2*a)
  let v := (-b-s)/(2*a)
  have he (z : ℂ) : quad a b c z = (a:ℂ)*((u-z)*(v-z)) := by
    dsimp [quad, u, v]
    field_simp
    linear_combination hs
  have hl : 1 ≤ ‖(a:ℂ)‖ := by rw [Complex.norm_intCast]; exact_mod_cast Int.one_le_abs ha
  have hh : ‖u-x‖*‖v-x‖ ≤ ‖quad a b c x‖ := by
    rw [he, norm_mul, norm_mul]
    exact le_mul_of_one_le_left (by positivity) hl
  rcases le_total ‖u-x‖ ‖v-x‖ with h | h
  · exact ⟨u, by simp only [he, sub_self, zero_mul, mul_zero], by rw [pow_two]; exact (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans hh⟩
  exact ⟨v, by simp only [he, sub_self, mul_zero], by rw [pow_two];exact (mul_le_mul_of_nonneg_right h (norm_nonneg _)).trans hh⟩

/-- If the two logarithms nearly cancel and the fixed correspondence
is excluded, the first period is near an algebraic number of degree two. -/
theorem Lift.approx {x y : ℂ} {A : MatZ} {N : ℕ} (h : Lift x y N A)
    (m n : ℕ) (hn : 0 < n) (l : ℤ) {K ε : ℝ} (hl : |(l:ℝ)| ≤ K)
    (hx : ¬Correspondence (m*n) (Andre.j x) (Andre.j y))
    (he : ‖(m:ℂ)*x-n*y-l‖ ≤ ε) (ht : (N:ℝ)*ε < 1) :
    ∃ (a b c : ℤ) (u : ℂ), a ≠ 0 ∧
      max |(a:ℝ)| (max |(b:ℝ)| |(c:ℝ)|) ≤ 5*((m:ℝ)+n+K)*(N:ℝ)^2 ∧
      (a:ℂ)*u^2+b*u+c = 0 ∧ ‖u-x‖^2 ≤ (N:ℝ)*ε := by
  let a := (m:ℤ)*A 1 0
  let b := (m:ℤ)*A 1 1-(n:ℤ)*A 0 0-l*A 1 0
  let c := -((n:ℤ)*A 0 1+l*A 1 1)
  have hh : quad a b c x = row A x 1 * ((m:ℂ)*x-n*y-l) := by
    have hz := h.row_eq
    unfold row at *
    dsimp only [quad,a,b,c]
    push_cast
    linear_combination -(n:ℂ)*hz
  have h₀ := zero_lt_one.trans_le h.left.1
  have hv : quad a b c x ≠ 0 := by
    rw [hh]
    exact mul_ne_zero (row_ne h.det_pos h₀) fun he => hx (affine_match h₀ hn l he)
  have hw : ‖quad a b c x‖ ≤ (N:ℝ)*ε := by
    rw [hh, norm_mul]
    exact mul_le_mul h.bounds.2 he (norm_nonneg _) (by positivity)
  have ha : a ≠ 0 := by
    intro ha
    simp only [quad,ha,Int.cast_zero,zero_mul,zero_add] at hv hw
    exact (hw.trans_lt ht).not_ge (by simpa only [min_eq_left h.left.1] using lattice_gap h₀ b c hv)
  obtain ⟨u,hu,hd⟩ := near_root (b:=b) (c:=c) ha x
  refine ⟨a,b,c,u,ha,max_le ?_ (max_le ?_ ?_),hu,hd.trans hw⟩
  all_goals
    let T := 5*(N:ℝ)^2
    have hT : 0 ≤ T := by positivity
    have hK : 0 ≤ K := (abs_nonneg _).trans hl
    have hm (p : ℕ) (i j : Fin 2) : |(p:ℝ)*(A i j:ℝ)| ≤ p*T := by
      rw [abs_mul, abs_of_nonneg (show 0 ≤ (p : ℝ) by positivity)]
      exact mul_le_mul_of_nonneg_left (h.matrix i j) (by positivity)
    have hu (i j : Fin 2) : |(l:ℝ)*(A i j:ℝ)| ≤ K*T := by
      rw [abs_mul];exact mul_le_mul hl (h.matrix i j) (abs_nonneg _) hK
    rw [show 5*((m:ℝ)+n+K)*(N:ℝ)^2 = m*T+n*T+K*T by unfold T;ring]
    simp only [a,b,c,Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_neg,Int.cast_natCast,abs_neg]
  · exact (hm m 1 0).trans (by linarith only [mul_nonneg hK hT, mul_nonneg (Nat.cast_nonneg n) hT])
  · exact (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add (hm m 1 1) (hm n 0 0))) (hu 1 0))
  · exact (abs_add_le _ _).trans (add_le_add ((hm n 0 1).trans (le_add_of_nonneg_left (by positivity))) (hu 1 1))

end
end ZilberPink.Legendre.CM.TripleCusp

/-!
## Two logarithmic identities with the same cusp lift

Choose the source period once by its nome. Each target period
then gives a logarithmic identity, up to an integer shift. The
real parts of the periods and the principal argument bound the
shifts, which are eventually constant along an ultrafilter.
-/

namespace ZilberPink.Legendre.CM.TripleCusp

open Coordinates.UpperCharts Node TwoPoles Filter
open scoped Topology
open private TwoPoles.lifts TwoPoles.nome_eq TwoPoles.nome_sub from ZilberPink.BoundaryMatch.CuspLog
noncomputable section

variable {I : Type*} {U : Ultrafilter I} {X Y Z : I → ℂ} {t : ℂ → ℂ} {m n k l : ℕ}

private theorem choose_lift (ht : AnalyticAt ℂ t 0) (ht₀ : t 0 = 1)
    (hj : ∀ᶠ s in 𝓝 0, ∀ z : ℂ, 0 < z.im → q z = s * t s → Andre.j z = s⁻¹)
    (hx : ∀ᶠ i in (U : Filter I), X i ≠ 0) (hx' : Tendsto (fun i => (X i)⁻¹) U (𝓝 0)) :
    ∃ w : I → ℂ, Tendsto (fun i => (w i).im) U atTop ∧
      ∀ᶠ i in (U : Filter I), q (w i) = (X i)⁻¹ * t (X i)⁻¹ ∧ Andre.j (w i) = X i ∧ Strip (w i) := by
  classical
  let good (i : I) (w : ℂ) := q w = (X i)⁻¹ * t (X i)⁻¹ ∧ Andre.j w = X i ∧ Strip w
  have he : ∀ᶠ i in (U : Filter I), ∃ w, good i w := by
    filter_upwards [hx, hx'.eventually (TwoPoles.lifts ht ht₀ hj)] with i hi h
    simpa only [good, Strip, inv_inv] using h (inv_ne_zero hi)
  let w i := if h : ∃ w, good i w then h.choose else 0
  have hw : ∀ᶠ i in (U : Filter I), good i (w i) := by
    filter_upwards [he] with i hi
    rw [show w i = hi.choose from dif_pos hi]
    exact hi.choose_spec
  refine ⟨w, ?_, hw⟩
  have hlim : Tendsto (fun i => (X i)⁻¹ * t (X i)⁻¹) U (𝓝 0) := by
    simpa using hx'.mul (ht.continuousAt.tendsto.comp hx')
  refine tendsto_atTop.mpr fun B => ?_
  have hh := hlim.norm.eventually (gt_mem_nhds (show ‖(0:ℂ)‖ < Real.exp (-(2*Real.pi)*B) by simp [Real.exp_pos]))
  filter_upwards [hw, hh] with i hi hb
  rw [← hi.1, q_exp, Complex.norm_exp, Real.exp_lt_exp, κ] at hb
  simp [Complex.mul_re, Complex.mul_im] at hb
  nlinarith only [hb, Real.pi_pos]

private theorem shift {x y w p : ℂ} (hm : 0 < m) (n : ℕ) (hw : Strip w) (hp : Strip p)
    (hx : q w = x⁻¹ * t x⁻¹) (hy : q p = y⁻¹ * t y⁻¹) :
    ∃ s : ℤ, |s| ≤ (↑(m+n+1) : ℤ) ∧
      cuspTerm t m n x y / m = κ * (w - (n*p+s)/m) := by
  let z := (m:ℂ)*w - n*p
  have he : cuspTerm t m n x y = Complex.log (q z) := by
    unfold cuspTerm z
    rw [TwoPoles.nome_sub, hx, hy]
    congr 1
    simp only [mul_pow, inv_pow, div_eq_mul_inv, mul_inv_rev, inv_inv]
    ring
  have hq : q z = q (Complex.log (q z) / κ) := by
    rw [q_exp (Complex.log _ / κ), mul_div_cancel₀ _ κ_ne, Complex.exp_log (q_ne _)]
  obtain ⟨s, hs⟩ := TwoPoles.nome_eq.mp hq
  have hk : κ * (z-s) = Complex.log (q z) := by
    rw [sub_eq_iff_eq_add.mpr hs, mul_div_cancel₀ _ κ_ne]
  refine ⟨s, ?_, ?_⟩
  · have harg : |(κ * (z-s)).im| ≤ Real.pi := by
      rw [hk, Complex.log_im]
      exact Complex.abs_arg_le_pi _
    simp [κ, Complex.mul_im, Complex.mul_re, abs_mul, abs_of_pos Real.pi_pos] at harg
    have hr : |z.re - (s:ℝ)| ≤ 1 := by nlinarith only [harg, Real.pi_pos]
    have hz : |z.re| ≤ (m : ℝ) + n := by
      simp only [z, Complex.sub_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
        zero_mul, sub_zero]
      refine (abs_sub ..).trans ?_
      rw [abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast]
      exact add_le_add (mul_le_of_le_one_right (by positivity) hw.2) (mul_le_of_le_one_right (by positivity) hp.2)
    have hh : |(s:ℝ)| ≤ m+n+1 := by
      rw [abs_le] at hr hz ⊢
      constructor <;> linarith
    exact_mod_cast hh
  rw [he, ←hk]
  unfold z
  have hn : (m:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  field_simp
  ring

private theorem choose_target {w p : I → ℂ} {M : I → ℕ} (hm : 0 < m) (n : ℕ)
    (hw : ∀ᶠ i in (U : Filter I), q (w i) = (X i)⁻¹ * t (X i)⁻¹ ∧ Andre.j (w i) = X i ∧ Strip (w i))
    (hp : ∀ᶠ i in (U : Filter I), q (p i) = (Y i)⁻¹ * t (Y i)⁻¹ ∧ Andre.j (p i) = Y i ∧ Strip (p i))
    (hM : ∀ᶠ i in (U : Filter I), 0 < M i ∧ Correspondence (M i) (X i) (Y i)) :
    ∃ (P : I → MatZ) (s : ℤ), |s| ≤ (↑(m+n+1) : ℤ) ∧ ∀ᶠ i in (U : Filter I),
      Lift (w i) (p i) (M i) (P i) ∧
      cuspTerm t m n (X i) (Y i) / m = κ * (w i - (n*p i+s)/m) := by
  classical
  let D : ℤ := ↑(m+n+1)
  have hs : ∀ᶠ i in (U : Filter I), ∃ s : ↥(Finset.Icc (-D) D),
      cuspTerm t m n (X i) (Y i) / m = κ * (w i - (n*p i+(s:ℤ))/m) := by
    filter_upwards [hw, hp] with i h₁ h₂
    obtain ⟨s, hb, he⟩ := shift hm n h₁.2.2 h₂.2.2 h₁.1 h₂.1
    exact ⟨⟨s, Finset.mem_Icc.mpr (abs_le.mp hb)⟩, he⟩
  obtain ⟨s, he⟩ := Ultrafilter.eventually_exists_iff.mp hs
  let P i := if h : ∃ A, Lift (w i) (p i) (M i) A then h.choose else 0
  refine ⟨P, s, abs_le.mpr (Finset.mem_Icc.mp s.2), ?_⟩
  filter_upwards [hw, hp, hM, he] with i h₁ h₂ hi he
  have hh : ∃ A, Lift (w i) (p i) (M i) A := by
    have hc : Correspondence (M i) (Andre.j (w i)) (Andre.j (p i)) := by
      rw [h₁.2.1, h₂.2.1]
      exact hi.2
    obtain ⟨A, hd, he⟩ := (correspondence_iff_frac hi.1
      (zero_lt_one.trans_le h₁.2.2.1) (zero_lt_one.trans_le h₂.2.2.1)).mp hc
    exact ⟨A, h₁.2.2, h₂.2.2, hi.1, hd, he⟩
  rw [show P i = hh.choose from dif_pos hh]
  exact ⟨hh.choose_spec, he⟩

/-- Two Hecke correspondences from one source admit logarithmic
identities with a common period and bounded constant shifts. The
identities do not require limits of the power ratios. -/
theorem aligned {M N : I → ℕ} (ht : AnalyticAt ℂ t 0) (ht₀ : t 0 = 1)
    (hj : ∀ᶠ s in 𝓝 0, ∀ z : ℂ, 0 < z.im → q z = s * t s → Andre.j z = s⁻¹)
    (hm : 0 < m) (hk : 0 < k)
    (hx : ∀ᶠ i in (U : Filter I), X i ≠ 0) (hy : ∀ᶠ i in (U : Filter I), Y i ≠ 0)
    (hz : ∀ᶠ i in (U : Filter I), Z i ≠ 0)
    (hx' : Tendsto (fun i => (X i)⁻¹) U (𝓝 0)) (hy' : Tendsto (fun i => (Y i)⁻¹) U (𝓝 0))
    (hz' : Tendsto (fun i => (Z i)⁻¹) U (𝓝 0))
    (hM : ∀ᶠ i in (U : Filter I), 0 < M i ∧ Correspondence (M i) (X i) (Y i))
    (hN : ∀ᶠ i in (U : Filter I), 0 < N i ∧ Correspondence (N i) (X i) (Z i)) :
    ∃ (w p q : I → ℂ) (P Q : I → MatZ) (s r : ℤ),
      |s| ≤ (↑(m+n+1) : ℤ) ∧ |r| ≤ (↑(k+l+1) : ℤ) ∧
      Tendsto (fun i => (w i).im) U atTop ∧ Tendsto (fun i => (p i).im) U atTop ∧
      Tendsto (fun i => (q i).im) U atTop ∧ ∀ᶠ i in (U : Filter I),
        Andre.j (w i) = X i ∧ Andre.j (p i) = Y i ∧ Andre.j (q i) = Z i ∧
        Lift (w i) (p i) (M i) (P i) ∧ Lift (w i) (q i) (N i) (Q i) ∧
        cuspTerm t m n (X i) (Y i) / m = κ * (w i - (n*p i+s)/m) ∧
        cuspTerm t k l (X i) (Z i) / k = κ * (w i - (l*q i+r)/k) := by
  obtain ⟨w, hw, ew⟩ := choose_lift ht ht₀ hj hx hx'
  obtain ⟨p, hp, ep⟩ := choose_lift ht ht₀ hj hy hy'
  obtain ⟨q, hq, eq⟩ := choose_lift ht ht₀ hj hz hz'
  obtain ⟨P, s, hs, es⟩ := choose_target hm n ew ep hM
  obtain ⟨Q, r, hr, er⟩ := choose_target hk l ew eq hN
  refine ⟨w, p, q, P, Q, s, r, hs, hr, hw, hp, hq, ?_⟩
  filter_upwards [ew, ep, eq, es, er] with i a b c d e
  exact ⟨a.2.1, b.2.1, c.2.1, d.1, e.1, d.2, e.2⟩

end
end ZilberPink.Legendre.CM.TripleCusp

/-!
## Monic quadratics from integral fractional linear maps

If the displacement from a fixed rational affine map is nonzero
and smaller than the reciprocal determinant after clearing the
fixed denominator, the fractional map has a nonconstant denominator.
-/

namespace ZilberPink.Legendre.CM.TripleCusp
open Coordinates.UpperCharts
open private lattice_gap from ZilberPink.PlaneCurves.Separation
noncomputable section

def delta (m n : ℕ) (s : ℤ) (w p : ℂ) := w-((n:ℂ)*p+s)/m
def offset (P : MatZ) := (P 1 1 : ℂ)/P 1 0
def linearCoeff (m n : ℕ) (s : ℤ) (P : MatZ) :=
  offset P - ((n:ℂ)*P 0 0/P 1 0 + s)/m
def constCoeff (m n : ℕ) (s : ℤ) (P : MatZ) :=
  0 - ((n:ℂ)*P 0 1/P 1 0 + s*offset P)/m
def monic (B C w : ℂ) := w^2+B*w+C

variable {w p : ℂ} {N m n : ℕ} {P : MatZ} {s : ℤ}

theorem offset_im (P : MatZ) : (offset P).im = 0 := by simp [offset, Complex.div_im]

theorem linearCoeff_im (P : MatZ) : (linearCoeff m n s P).im = 0 := by
  simp [linearCoeff, offset_im, Complex.div_im, Complex.mul_im]

theorem constCoeff_im (P : MatZ) : (constCoeff m n s P).im = 0 := by
  simp [constCoeff, offset_im, Complex.div_im, Complex.mul_im]

theorem Lift.monic_eq (h : Lift w p N P) (hm : 0 < m) (hc : P 1 0 ≠ 0) :
    monic (linearCoeff m n s P) (constCoeff m n s P) w =
      delta m n s w p * (w + offset P) := by
  have hm' : (m:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hc' : (P 1 0:ℂ) ≠ 0 := Int.cast_ne_zero.mpr hc
  have he := h.row_eq
  unfold row at he
  unfold monic linearCoeff constCoeff delta offset
  field_simp
  linear_combination -(n:ℂ)*he

theorem Lift.pole_ne (h : Lift w p N P) (hm : 0 < m) (hd : delta m n s w p ≠ 0)
    (he : ‖delta m n s w p * ((N:ℂ)*m)‖ < 1) : P 1 0 ≠ 0 := by
  intro hc
  let b := (m:ℤ)*P 1 1-(n:ℤ)*P 0 0
  let d := -((n:ℤ)*P 0 1+s*P 1 1)
  have hz := h.row_eq
  have hm' : (m:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hh : (b:ℂ)*w + d = row P w 1 * (m:ℂ) * delta m n s w p := by
    unfold row at *
    dsimp only [b,d,delta]
    rw [hc] at hz ⊢
    push_cast at hz ⊢
    field_simp
    linear_combination -(n:ℂ)*hz
  have hv : (b:ℂ)*w+d ≠ 0 := by
    rw [hh]
    exact mul_ne_zero (mul_ne_zero (row_ne h.det_pos (zero_lt_one.trans_le h.left.1)) hm') hd
  have hl := lattice_gap (zero_lt_one.trans_le h.left.1) b d hv
  rw [min_eq_left h.left.1,hh,norm_mul,norm_mul] at hl
  rw [norm_mul,norm_mul,Complex.norm_natCast,mul_comm] at he
  exact he.not_ge (hl.trans (by gcongr; exact h.bounds.2))

theorem Lift.pole_le (h : Lift w p N P) (hc : P 1 0 ≠ 0) :
    ‖w + offset P‖ ≤ ‖(N:ℂ)‖ := by
  have hh : (P 1 0:ℂ) * (w+offset P) = row P w 1 := by
    have hc' : (P 1 0:ℂ) ≠ 0 := Int.cast_ne_zero.mpr hc
    unfold offset row
    field_simp
  have hl : 1 ≤ ‖(P 1 0:ℂ)‖ := by
    rw [Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs hc
  calc
    _ ≤ ‖(P 1 0:ℂ)‖ * ‖w+offset P‖ := le_mul_of_one_le_left (norm_nonneg _) hl
    _ ≤ _ := by rw [←norm_mul, hh, Complex.norm_natCast]; exact h.bounds.2

end
end ZilberPink.Legendre.CM.TripleCusp
