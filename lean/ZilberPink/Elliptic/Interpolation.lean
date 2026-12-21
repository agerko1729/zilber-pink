import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.ExponentialBounds
import ZilberPink.Elliptic.Relation
import ZilberPink.Elliptic.Weierstrass
import ZilberPink.RatioLogDisks
import ZilberPink.RatioLogNodes

/-!
# An interpolation bound for the first possibly nonzero coefficient

Remove the zero at the origin, square the quotient and divide
by a nodal polynomial. Its boundary bounds on the punctured
disk use the small values on the interior circles. No parity
assumption on the order of vanishing is needed.
-/

namespace ZilberPink.Schneider

open Filter CauchyJet RatioLog
open scoped Topology
noncomputable section

/-- Division by the central monomial, with the removable value specified. -/
theorem remove_zero {f : ℂ → ℂ} {H : ℕ} (hf : AnalyticAt ℂ f 0)
    (hz : ∀ i < H, coefficient f i = 0) :
    ∃ u : ℂ → ℂ, u 0 = coefficient f H ∧ (∀ z, f z = z^H * u z) ∧
      ∀ z, AnalyticAt ℂ f z → AnalyticAt ℂ u z := by
  obtain ⟨F,ha,he⟩ := hf.exists_eq_sum_add_pow_mul (H+1)
  let u := fun z : ℂ => coefficient f H + z * F z
  have h (z : ℂ) : f z = z^H * u z := by
    have hb : (∑ i ∈ Finset.range H, (z^i / i.factorial) • iteratedDeriv i f 0) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      rw [div_eq_mul_inv,mul_smul,←coefficient,hz i (Finset.mem_range.mp hi),smul_zero]
    rw [he z,Finset.sum_range_succ,hb,zero_add,pow_succ]
    simp only [u,coefficient,smul_eq_mul,div_eq_mul_inv]
    ring
  refine ⟨u,by simp [u],h,fun z hz => ?_⟩
  by_cases h₀ : z = 0
  · subst z
    exact analyticAt_const.add (analyticAt_id.mul ha)
  have hu : AnalyticAt ℂ (fun t : ℂ => f t / t^H) z :=
    hz.div (analyticAt_id.pow H) (pow_ne_zero _ h₀)
  refine hu.congr ?_
  filter_upwards [eventually_ne_nhds h₀] with t ht
  rw [h,mul_div_cancel_left₀ _ (pow_ne_zero _ ht)]

private def v {M : ℕ} (i : Fin M) : ℂ := (i.val + 1 : ℕ)
private def W (M : ℕ) (z : ℂ) := nodal M 1 (z-1)

private theorem shift_node {M : ℕ} (i : Fin M) (z : ℂ) : z - 1 - node i = z - v i := by
  simp only [node,v,Nat.cast_add,Nat.cast_one]
  ring

private theorem node_bounds {M : ℕ} (i : Fin M) : 1 ≤ ‖v i‖ ∧ ‖v i‖ ≤ M := by
  rw [v,Complex.norm_natCast]
  exact ⟨by exact_mod_cast (show 1 ≤ i.val + 1 by omega),by exact_mod_cast i.isLt⟩

private theorem norm_W (M : ℕ) (z : ℂ) : ‖W M z‖ = ∏ i : Fin M, ‖z-v i‖ := by
  simp only [W,nodal,pow_one,norm_prod,shift_node]

private theorem W_zero (M : ℕ) : 0 < ‖W M 0‖ ∧ ‖W M 0‖ ≤ (M:ℝ)^M := by
  simp only [norm_W,zero_sub,norm_neg]
  refine ⟨Finset.prod_pos fun i _ => zero_lt_one.trans_le (node_bounds i).1,?_⟩
  calc
    _ ≤ ∏ _i : Fin M, (M:ℝ) := Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => (node_bounds i).2
    _ = _ := by simp

private theorem W_outer {M : ℕ} (hm : 1 ≤ (M:ℝ)) {z : ℂ} (hz : ‖z‖ = 2*(M:ℝ)^2) :
    ‖W M 0 / W M z‖ ≤ ((M:ℝ)^M)⁻¹ := by
  have hb : ((M:ℝ)^M)^2 ≤ ‖W M z‖ := by
    rw [norm_W,pow_right_comm]
    calc
      _ = ∏ _i : Fin M, (M:ℝ)^2 := by simp
      _ ≤ _ := Finset.prod_le_prod (fun _ _ => by positivity) fun i _ => by
        nlinarith [norm_sub_norm_le z (v i),(node_bounds i).2]
  rw [norm_div,←one_div,div_le_div_iff₀ (lt_of_lt_of_le (by positivity) hb) (by positivity),one_mul]
  exact (mul_le_mul_of_nonneg_right (W_zero M).2 (by positivity)).trans (by rwa [pow_two] at hb)

private theorem W_inner {M : ℕ} (hm : 2 ≤ (M:ℝ)) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1/2)
    {z : ℂ} {i : Fin M} (hz : ‖z-v i‖ = r) :
    ‖W M 0 / W M z‖ ≤ ((M:ℝ)^M)^2 / r := by
  have h := inner_nodal 1 hr hr' (i:=i) (z:=z-1) (by rwa [shift_node])
  simp only [pow_one,mul_one] at h
  have hb : r ≤ (M:ℝ)^M * ‖W M z‖ :=
    h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hm M) (norm_nonneg _))
  have hp : 0 < ‖W M z‖ := pos_of_mul_pos_right (hr.trans_le hb) (by positivity)
  rw [norm_div,div_le_div_iff₀ hp hr,pow_two,mul_assoc]
  exact mul_le_mul (W_zero M).2 hb hr.le (by positivity)

private theorem interpolation {M H : ℕ} {q r : ℝ} (hm : 2 ≤ (M:ℝ)) (hq : 2 ≤ q)
    (hM : (M:ℝ)^M = q^4) (hr : r = (q^16)⁻¹) {f : ℂ → ℂ}
    (hf : ∀ z, ‖z‖ ≤ 2*(M:ℝ)^2 → AnalyticAt ℂ f z) (hzero : ∀ j < H, coefficient f j = 0)
    (hout : ∀ z, ‖z‖ = 2*(M:ℝ)^2 → ‖f z‖ ≤ q^H)
    (hin : ∀ i : Fin M, ∀ z, ‖z-v i‖ = r → ‖f z‖ ≤ q^H*r^H) :
    ‖coefficient f H‖ ≤ (q^H)⁻¹ := by
  have hp : 0 < q := by linarith
  have hR : 0 < 2*(M:ℝ)^2 := by positivity
  have hpos : 0 < r := by rw [hr]; positivity
  have hsmall : r ≤ 1/2 := by
    rw [hr,one_div]
    exact inv_anti₀ (by norm_num) (hq.trans (le_self_pow₀ (by linarith) (by decide)))
  obtain ⟨u,hu,he,ha⟩ := remove_zero (hf 0 (by rw [norm_zero];exact hR.le)) hzero
  let g := fun z => (u z)^2 * (W M 0 / W M z)^H
  have test {z : ℂ} {x y : ℝ} (hx : ‖u z‖ ≤ x^H) (hy : ‖W M 0 / W M z‖ ≤ y)
      (hb : x^2*y ≤ (q⁻¹)^2) : ‖g z‖ ≤ ((q^H)⁻¹)^2 := by
    rw [show g z = (u z)^2 * (W M 0 / W M z)^H from rfl,norm_mul,norm_pow,norm_pow,←inv_pow]
    calc
      _ ≤ (x^H)^2 * y^H := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hx _)
        (pow_le_pow_left₀ (norm_nonneg _) hy _) (by positivity) (by positivity)
      _ = (x^2*y)^H := by rw [mul_pow,pow_right_comm]
      _ ≤ ((q⁻¹)^2)^H := pow_le_pow_left₀ (mul_nonneg (sq_nonneg _) ((norm_nonneg _).trans hy)) hb _
      _ = _ := pow_right_comm ..
  have ganalytic (z : ℂ) (hz : ‖z‖ ≤ 2*(M:ℝ)^2) (hn : ∀ i : Fin M, r ≤ ‖z-v i‖) :
      AnalyticAt ℂ g z := by
    have hs : AnalyticAt ℂ (fun w : ℂ => w-1) z := analyticAt_id.sub analyticAt_const
    have hW : AnalyticAt ℂ (W M) z := (analytic_nodal M 1 (z-1)).comp_of_eq hs rfl
    have hne : W M z ≠ 0 := nodal_ne 1 (fun i => by rw [shift_node]; exact hpos.trans_le (hn i))
    exact ((ha z (hf z hz)).pow 2).mul ((analyticAt_const.div hW hne).pow H)
  have gouter (z : ℂ) (hz : ‖z‖ = 2*(M:ℝ)^2) : ‖g z‖ ≤ ((q^H)⁻¹)^2 := by
    have hW := W_outer (by linarith : 1 ≤ (M:ℝ)) hz
    rw [hM] at hW
    apply test (x:=q) _ hW
    · apply le_of_eq
      field_simp
    have h := hout z hz
    rw [he z,norm_mul,norm_pow] at h
    exact (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (by nlinarith))).trans h
  have ginner (z : ℂ) (i : Fin M) (hz : ‖z-v i‖ = r) : ‖g z‖ ≤ ((q^H)⁻¹)^2 := by
    have hW := W_inner hm hpos hsmall hz
    rw [hM] at hW
    have hnorm : 1/2 ≤ ‖z‖ := by
      have h := norm_sub_norm_le (v i) z
      rw [norm_sub_rev,hz] at h
      linarith [(node_bounds i).1]
    have hx : ‖u z‖ ≤ (q^2*r)^H := by
      have h := hin i z hz
      rw [he z,norm_mul,norm_pow,←mul_pow] at h
      apply le_of_mul_le_mul_left _ (pow_pos (by linarith : 0 < ‖z‖) H)
      refine h.trans ?_
      rw [←mul_pow]
      apply pow_le_pow_left₀ (by positivity)
      rw [show ‖z‖*(q^2*r) = (‖z‖*q)*(q*r) by ring]
      exact le_mul_of_one_le_left (by positivity) (by nlinarith)
    apply test hx hW
    calc
      (q^2*r)^2*((q^4)^2/r) = (q⁻¹)^4 := by rw [hr];field_simp
      _ ≤ (q⁻¹)^2 := pow_le_pow_of_le_one (by positivity) ((inv_le_one₀ hp).mpr (by linarith)) (by decide)
  have h : ‖g 0‖ ≤ ((q^H)⁻¹)^2 := by
    apply annular ganalytic (fun z hz _ => gouter z hz) _ (by simpa using hR)
    · intro i
      rw [zero_sub,norm_neg]
      linarith [(node_bounds i).1]
    rintro z _ _ ⟨i,hi⟩
    exact ginner z i hi
  simp only [g,hu,div_self (norm_pos_iff.mp (W_zero M).1),one_pow,mul_one,norm_pow] at h
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp h

/-- Interpolate from circles about the positive integers up to four times the parameter. -/
theorem uniform_interpolation {n H : ℕ} (hn : 1 ≤ n) {f : ℂ → ℂ} :
    let M := 4*n
    let m := (M:ℝ)
    let R := 2*m^2
    let r := (m^(4*M))⁻¹
    (∀ z, ‖z‖ ≤ R → AnalyticAt ℂ f z) → (∀ j < H, coefficient f j = 0) →
    (∀ z, ‖z‖ = R → ‖f z‖ ≤ m^(H*n)) →
    (∀ i : ℕ, 1 ≤ i → i ≤ M → ∀ z, ‖z-(i:ℂ)‖ = r → ‖f z‖ ≤ m^(H*n)*r^H) →
    ‖coefficient f H‖ ≤ (m^(H*n))⁻¹ := by
  intro M m R r hf hzero hout hin
  have hm : 2 ≤ m := by
    change (2:ℝ) ≤ (M:ℝ)
    exact_mod_cast (show 2 ≤ M by unfold M;omega)
  have hq : 2 ≤ m^n := hm.trans (le_self_pow₀ (by linarith) (by omega))
  have he : m^M = (m^n)^4 := by rw [←pow_mul,show n*4=M by unfold M;omega]
  have hr : r = ((m^n)^16)⁻¹ := by rw [←pow_mul,show n*16=4*M by unfold M;omega]
  rw [show m^(H*n) = (m^n)^H by rw [Nat.mul_comm,pow_mul]] at hout hin ⊢
  exact interpolation hm hq he hr hf hzero hout (fun i => hin (i.val+1) (by omega) i.isLt)

end
end ZilberPink.Schneider

/-!
## Uniform interpolation of an elliptic auxiliary polynomial

Homogenize each monomial separately in the analytic quotient for
each elliptic coordinate. The resulting denominator equals one
at the center, preserving the first possibly nonzero coefficient.
-/

namespace ZilberPink.Schneider.Curve

open Filter Metric CauchyJet
open scoped Topology
noncomputable section

variable {L : ℕ}

/-- Bounds for both periods, their scales and the affine arguments. -/
structure RayBounds (D E : Curve) (u v α β s : ℂ) (ε B : ℝ) : Prop where
  one : 1 ≤ B
  re₁ : |D.tau.re| ≤ 1
  im₁ : 1/2 ≤ D.tau.im
  re₂ : |E.tau.re| ≤ 1
  im₂ : 1/2 ≤ E.tau.im
  scale₁ : Real.posLog ‖D.w‖ ≤ B
  scale₂ : Real.posLog ‖E.w‖ ≤ B
  dist₁ : ε ≤ infDist u D.L.lattice
  dist₂ : ε ≤ infDist v E.L.lattice
  start₁ : ‖u‖ ≤ B
  start₂ : ‖v‖ ≤ B
  slope : ‖s‖ ≤ B
  speed : ‖α+β*s‖ ≤ B

def RayRegular (D E : Curve) (u v α β s t : ℂ) : Prop :=
  u+t ∉ D.L.lattice ∧ u+s*t ∉ D.L.lattice ∧ v+(α+β*s)*t ∉ E.L.lattice

private theorem norm_le_exp {z : ℂ} {a : ℝ} (h : Real.posLog ‖z‖ ≤ a) : ‖z‖ ≤ Real.exp a := by
  by_cases hz : z = 0
  · simp only [hz,norm_zero]; positivity
  exact (Real.log_le_iff_le_exp (norm_pos_iff.mpr hz)).mp ((le_max_right ..).trans h)

private theorem sum_exp {a : ℝ} (f : Fin (L+1) → ℂ) (h : ∀ i, ‖f i‖ ≤ Real.exp a) :
    ‖∑ i, f i‖ ≤ Real.exp ((L:ℝ)+a) := by
  rw [Real.exp_add]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => h i).trans ?_)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  exact mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (by positivity)

private def term (f g : ℂ → ℂ) (i : Fin (L+1)) (z : ℂ) := f z^i.val * g z^(L-i.val)

private theorem term_eq {f g : ℂ → ℂ} {z x : ℂ} (h : f z = g z*x) (i : Fin (L+1)) :
    term f g i z = g z^L * x^i.val := by
  rw [term,h,mul_pow,mul_right_comm,←pow_add,Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt)]

private theorem term_bound {R S : ℝ} {f g : ℂ → ℂ}
    (hf : DiskBound f R (Real.exp S)) (hg : DiskBound g R (Real.exp S)) (i : Fin (L+1)) :
    DiskBound (term f g i) R (Real.exp ((L:ℝ)*S)) := by
  refine ⟨hf.pos,fun z hz => ((hf.analytic z hz).pow _).mul ((hg.analytic z hz).pow _),fun z hz => ?_⟩
  rw [term,norm_mul,norm_pow,norm_pow,Real.exp_nat_mul]
  calc
    _ ≤ Real.exp S ^ i.val * Real.exp S ^ (L-i.val) := by gcongr; exacts [hf.bound z hz,hg.bound z hz]
    _ = _ := by rw [←pow_add,Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt)]

/-- Use one common denominator for the entire polynomial table. -/
theorem homogenize {R S K : ℝ} (c : Table L)
    (hc : ∀ i j k, ‖(c i j k:ℂ)‖ ≤ Real.exp K)
    {g₁ g₂ g₃ f₁ f₂ f₃ : ℂ → ℂ}
    (ha : DiskBound g₁ R (Real.exp S)) (hb : DiskBound g₂ R (Real.exp S)) (hd : DiskBound g₃ R (Real.exp S))
    (hx : DiskBound f₁ R (Real.exp S)) (hy : DiskBound f₂ R (Real.exp S)) (hz : DiskBound f₃ R (Real.exp S)) :
    ∃ F : ℂ → ℂ, DiskBound F R (Real.exp (K+3*(L:ℝ)*(1+S))) ∧
      ∀ t x y z, f₁ t = g₁ t*x → f₂ t = g₂ t*y → f₃ t = g₃ t*z →
        F t = (g₁ t*g₂ t*g₃ t)^L * planeValue c x y z := by
  let F := fun t => ∑ i, ∑ j, ∑ k, (c i j k:ℂ) * term f₁ g₁ i t * term f₂ g₂ j t * term f₃ g₃ k t
  have h₁ := term_bound (L:=L) hx ha
  have h₂ := term_bound (L:=L) hy hb
  have h₃ := term_bound (L:=L) hz hd
  refine ⟨F,⟨hx.pos,?_,?_⟩,?_⟩
  · intro t ht
    exact Finset.analyticAt_fun_sum _ fun i _ => Finset.analyticAt_fun_sum _ fun j _ =>
      Finset.analyticAt_fun_sum _ fun k _ => (((analyticAt_const.mul ((h₁ i).analytic t ht)).mul
        ((h₂ j).analytic t ht)).mul ((h₃ k).analytic t ht))
  · intro t ht
    let a := (L:ℝ)*S
    rw [show K+3*(L:ℝ)*(1+S) = L+(L+(L+(K+a+a+a))) by unfold a;ring]
    apply sum_exp
    intro i
    apply sum_exp
    intro j
    apply sum_exp
    intro k
    simp only [norm_mul,Real.exp_add]
    gcongr
    exacts [hc i j k,(h₁ i).bound t ht,(h₂ j).bound t ht,(h₃ k).bound t ht]
  intro t x y z h₁ h₂ h₃
  unfold F planeValue
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [term_eq h₁, term_eq h₂, term_eq h₃,mul_pow,mul_pow]
  ring

/-- Numerator and denominator are holomorphic throughout the disk.
Only the interpretation of their quotient excludes lattice poles. -/
theorem uniform_table_quotient (ε : ℝ) (hε : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∀ {L : ℕ} {D E : Curve} {u v α β s : ℂ} {B R K : ℝ},
      RayBounds D E u v α β s ε B → 1 ≤ R → 0 ≤ K → ∀ c : Table L,
      (∀ i j k, ‖(c i j k:ℂ)‖ ≤ Real.exp K) →
      let T := Real.exp (K+A*((L:ℝ)+1)*(B*R)^3)
      ∃ g f : ℂ → ℂ, g 0 = 1 ∧ DiskBound g R T ∧ DiskBound f R T ∧
        ∀ t, ‖t‖ ≤ R → RayRegular D E u v α β s t → g t ≠ 0 ∧ f t = g t * D.ray E c u v α β s t := by
  obtain ⟨A,hA,h⟩ := uniform_ray_quotient ε hε
  refine ⟨3*(3+A),by positivity,?_⟩
  intro L D E u v α β s B R K hp hR hK c hc T
  have hB := hp.one
  let X := (B*R)^3
  let S := (2+A)*X
  have hBR := le_mul_of_one_le_right (show 0 ≤ B by positivity) hR
  have hX : B ≤ X := hBR.trans (le_self_pow₀ (hB.trans hBR) (by decide))
  have hs : 0 ≤ S := by unfold S X; positivity
  have hq (D : Curve) (u b : ℂ) (hr : |D.tau.re| ≤ 1) (hi : 1/2 ≤ D.tau.im)
      (hw : Real.posLog ‖D.w‖ ≤ B) (hu : ε ≤ infDist u D.L.lattice) (hu' : ‖u‖ ≤ B) (hb : ‖b‖ ≤ B) :
      ∃ g f : ℂ → ℂ, g 0 = 1 ∧ DiskBound g R (Real.exp S) ∧ DiskBound f R (Real.exp S) ∧
        ∀ t, ‖t‖ ≤ R → u+b*t ∉ D.L.lattice → g t ≠ 0 ∧ f t = g t * D.xFn (u+b*t) := by
    obtain ⟨g,f,hg,hf⟩ := h D hr hi u b hu B R hB hR hu' hb
    have ha : A*(B*R)^3 ≤ S := by change A*X ≤ (2+A)*X; linarith
    have hb : 2*Real.posLog ‖D.w‖+A*(B*R)^3 ≤ S := by
      change 2*Real.posLog ‖D.w‖+A*X ≤ (2+A)*X
      linarith
    exact ⟨g,f,hg,⟨by positivity,fun t ht => (hf t ht).1,fun t ht => norm_le_exp ((hf t ht).2.2.1.trans ha)⟩,
      ⟨by positivity,fun t ht => (hf t ht).2.1,fun t ht => norm_le_exp ((hf t ht).2.2.2.1.trans hb)⟩,
      fun t ht => (hf t ht).2.2.2.2⟩
  obtain ⟨g₁,f₁,a,h₁,k₁,e₁⟩ := hq D u 1 hp.re₁ hp.im₁ hp.scale₁ hp.dist₁ hp.start₁ (by simpa using hB)
  obtain ⟨g₂,f₂,b,h₂,k₂,e₂⟩ := hq D u s hp.re₁ hp.im₁ hp.scale₁ hp.dist₁ hp.start₁ hp.slope
  obtain ⟨g₃,f₃,d,h₃,k₃,e₃⟩ := hq E v (α+β*s) hp.re₂ hp.im₂ hp.scale₂ hp.dist₂ hp.start₂ hp.speed
  obtain ⟨f,hf,he⟩ := homogenize c hc h₁ h₂ h₃ k₁ k₂ k₃
  let g := fun t => (g₁ t*g₂ t*g₃ t)^L
  have ht : Real.exp (K+3*(L:ℝ)*(1+S)) ≤ T := by
    apply Real.exp_le_exp.mpr
    change K+3*(L:ℝ)*(1+S) ≤ K+3*(3+A)*((L:ℝ)+1)*X
    rw [show 3*(3+A)*((L:ℝ)+1)*X = 3*((L:ℝ)+1)*((3+A)*X) by ring]
    have hh : 1+S ≤ (3+A)*X := by unfold S; linarith
    gcongr
    linarith
  refine ⟨g,f,by simp [g,a,b,d],⟨hf.pos,?_,?_⟩,⟨hf.pos,hf.analytic,fun t h => (hf.bound t h).trans ht⟩,?_⟩
  · intro t h
    exact (((h₁.analytic t h).mul (h₂.analytic t h)).mul (h₃.analytic t h)).pow _
  · intro t h
    rw [show g t = (g₁ t*g₂ t*g₃ t)^L from rfl,norm_pow,norm_mul,norm_mul]
    calc
      _ ≤ (Real.exp S * Real.exp S * Real.exp S)^L := by
        gcongr
        exacts [h₁.bound t h,h₂.bound t h,h₃.bound t h]
      _ ≤ Real.exp (K+3*(L:ℝ)*(1+S)) := by
        rw [←Real.exp_add,←Real.exp_add,←Real.exp_nat_mul,Real.exp_le_exp]
        linarith only [hK,Nat.cast_nonneg (α:=ℝ) L]
      _ ≤ _ := ht
  intro t h hr
  simp only [one_mul] at e₁
  obtain ⟨ha,ea⟩ := e₁ t h hr.1
  obtain ⟨hb,eb⟩ := e₂ t h hr.2.1
  obtain ⟨hd,ed⟩ := e₃ t h hr.2.2
  exact ⟨pow_ne_zero _ (mul_ne_zero (mul_ne_zero ha hb) hd),he _ _ _ _ ea eb ed⟩

private theorem coefficient_unit {f g p : ℂ → ℂ} {H k : ℕ} (hf : AnalyticAt ℂ f 0)
    (hg : AnalyticAt ℂ g 0) (hg₀ : g 0 = 1) (he : f =ᶠ[𝓝 0] fun z => g z * p z)
    (hz : ∀ j < H, coefficient p j = 0) (hk : k ≤ H) : coefficient f k = coefficient p k := by
  have hne : g 0 ≠ 0 := hg₀.trans_ne one_ne_zero
  have hp : AnalyticAt ℂ p 0 := by
    refine (hf.div hg hne).congr ?_
    filter_upwards [he,hg.continuousAt.eventually_ne hne] with z he hn
    change f z / g z = p z
    rw [he,mul_div_cancel_left₀ _ hn]
  have h (j : ℕ) (hj : j < H) : iteratedDeriv j p 0 = 0 := by
    have ht := hz j hj
    rw [coefficient,smul_eq_mul,mul_eq_zero] at ht
    exact ht.resolve_left (inv_ne_zero (Nat.cast_ne_zero.mpr j.factorial_ne_zero))
  rw [coefficient,coefficient,he.iteratedDeriv_eq,iteratedDeriv_fun_mul hg.contDiffAt hp.contDiffAt,
    Finset.sum_eq_single 0]
  · simp [hg₀]
  · intro j hj hne
    have hl := Finset.mem_range.mp hj
    rw [h (k-j) (by omega),mul_zero]
  simp

private theorem regular_near_zero {D E : Curve} {u v α β s : ℂ} {ε B : ℝ}
    (hε : 0 < ε) (hp : RayBounds D E u v α β s ε B) :
    ∀ᶠ t in 𝓝 0, RayRegular D E u v α β s t := by
  have he (D : Curve) (a b : ℂ) (ha : ε ≤ infDist a D.L.lattice) :
      ∀ᶠ t : ℂ in 𝓝 0, a+b*t ∉ D.L.lattice := by
    have hd := (D.L.isClosed_lattice.notMem_iff_infDist_pos ⟨0,D.L.lattice.zero_mem⟩).mpr (hε.trans_le ha)
    have ht : Tendsto (fun t : ℂ => a+b*t) (𝓝 0) (𝓝 a) := by
      simpa using (show Continuous (fun t : ℂ => a+b*t) by fun_prop).tendsto 0
    exact ht.eventually (D.L.isClosed_lattice.isOpen_compl.eventually_mem hd)
  simpa only [RayRegular,one_mul] using (he D u 1 hp.dist₁).and ((he D u s hp.dist₁).and (he E v (α+β*s) hp.dist₂))

/-- The boundary condition on the inner circles concerns the original
meromorphic function. The growth allowance pays for its denominator
on those circles and its numerator on the outside circle. -/
theorem uniform_ray_interpolation (ε : ℝ) (hε : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∀ {L n H : ℕ} {D E : Curve} {u v α β s : ℂ} {B K : ℝ},
      RayBounds D E u v α β s ε B → 1 ≤ n → 0 ≤ K → ∀ c : Table L,
      (∀ i j k, ‖(c i j k:ℂ)‖ ≤ Real.exp K) →
      let M := 4*n
      let m := (M:ℝ)
      let R := 2*m^2
      let r := (m^(4*M))⁻¹
      let p := D.ray E c u v α β s
      let a := ((H*n:ℕ):ℝ)/2
      K + A*((L:ℝ)+1)*(B*R)^3 ≤ a → (∀ j < H, coefficient p j = 0) →
      (∀ i : ℕ, 1 ≤ i → i ≤ M → ∀ z, ‖z-(i:ℂ)‖ = r →
        RayRegular D E u v α β s z ∧ ‖p z‖ ≤ Real.exp a * r^H) →
      ‖coefficient p H‖ ≤ (m^(H*n))⁻¹ := by
  obtain ⟨A,hA,h⟩ := uniform_table_quotient ε hε
  refine ⟨A,hA,?_⟩
  intro L n H D E u v α β s B K hp hn hK c hc M m R r p a hcost hzero hin
  have hm : 4 ≤ m := by
    change (4:ℝ) ≤ (M:ℝ)
    exact_mod_cast (show 4 ≤ M by unfold M;omega)
  have hR : 1 ≤ R := by unfold R;nlinarith
  have hpos : 0 < r := by unfold r;positivity
  have hr : r ≤ 1 := (inv_le_one₀ (by positivity)).mpr (one_le_pow₀ (by linarith : 1 ≤ m))
  have hT := Real.exp_le_exp.mpr hcost
  have ha : 1 ≤ Real.exp a := Real.one_le_exp_iff.mpr (by unfold a;positivity)
  have hpow : Real.exp a * Real.exp a ≤ m^(H*n) := by
    rw [←Real.exp_add,show a+a = ((H*n:ℕ):ℝ)*1 by unfold a;ring,Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Real.exp_one_lt_three]) _
  obtain ⟨g,f,hg₀,hg,hf,he⟩ := h hp hR hK c hc
  have hz₀ : ‖(0:ℂ)‖ ≤ R := by rw [norm_zero];linarith
  have he₀ : f =ᶠ[𝓝 0] fun t => g t * p t := by
    filter_upwards [ball_mem_nhds 0 hf.pos, regular_near_zero hε hp] with t ht hu
    exact (he t (mem_ball_zero_iff.mp ht).le hu).2
  have hj (k : ℕ) (hk : k ≤ H) : coefficient f k = coefficient p k :=
    coefficient_unit (hf.analytic 0 hz₀) (hg.analytic 0 hz₀) hg₀ he₀ hzero hk
  rw [←hj H le_rfl]
  apply uniform_interpolation hn hf.analytic (fun j hh => (hj j hh.le).trans (hzero j hh))
  · exact fun z hz => ((hf.bound z hz.le).trans hT).trans
      ((le_mul_of_one_le_right (Real.exp_pos a).le ha).trans hpow)
  intro i hi hi' z hz
  have hnorm : ‖z‖ ≤ R := by
    have hl := norm_sub_norm_le z (i:ℂ)
    rw [Complex.norm_natCast,hz] at hl
    have hk : (i:ℝ) ≤ m := Nat.cast_le.mpr hi'
    unfold R
    nlinarith
  obtain ⟨hr,hb⟩ := hin i hi hi' z hz
  rw [(he z hnorm hr).2,norm_mul]
  refine (mul_le_mul ((hg.bound z hnorm).trans hT) hb (norm_nonneg _) (Real.exp_pos a).le).trans ?_
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right hpow (pow_nonneg hpos.le _)

end
end ZilberPink.Schneider.Curve
