import ZilberPink.SchneiderMultiplicity

namespace ZilberPink.Schneider.Ramified

open Legendre.AtInfinity Legendre.CuspBalance Polynomial Filter
open scoped Topology
noncomputable section
variable {f g : ℂ → ℂ}

private theorem order_value (hf : AnalyticAt ℂ f 0) (p : Polynomial ℂ) (hp : p ≠ 0) :
    ∃ k : ℕ, k ≤ p.natDegree ∧
      analyticOrderAt (fun t => p.eval (f t)) 0 =
        (k:ℕ∞)*analyticOrderAt (fun t => f t - f 0) 0 := by
  generalize h : p.natDegree = n
  induction n using Nat.strong_induction_on generalizing p with
  | h n ih =>
    by_cases he : p.eval (f 0) = 0
    swap
    · rw [(analytic_poly p hf).analyticOrderAt_eq_zero.mpr he]
      exact ⟨0,Nat.zero_le n,by simp⟩
    obtain ⟨q,hq⟩ := dvd_iff_isRoot.mpr he
    have hn : q ≠ 0 := fun e => hp (by rw [hq,e,mul_zero])
    rw [hq,natDegree_mul (X_sub_C_ne_zero _) hn,natDegree_X_sub_C] at h
    obtain ⟨k,hk,hs⟩ := ih q.natDegree (by omega) q hn rfl
    have ht : (fun t => p.eval (f t)) = (fun t => f t - f 0) * (fun t => q.eval (f t)) := by
      funext t
      simp [hq]
    refine ⟨1+k,by omega,?_⟩
    rw [ht,analyticOrderAt_mul (hf.fun_sub analyticAt_const) (analytic_poly q hf),
      hs,Nat.cast_add,Nat.cast_one,add_mul,one_mul]

theorem ramification (hg : AnalyticAt ℂ g 0) (hv : ¬∀ᶠ t in 𝓝 0, g t = g 0)
    {B : Polynomial ℂ} (he : ∀ᶠ t in 𝓝 0, (deriv g t)^2 = B.eval (g t)) :
    analyticOrderAt (fun t => g t - g 0) 0 ≤ 2 := by
  have ha := hg.analyticOrderAt_deriv_add_one
  have hn : analyticOrderAt (deriv g) 0 ≠ ⊤ := by
    intro h
    rw [h,top_add] at ha
    exact hv ((analyticOrderAt_eq_top.mp ha.symm).mono fun t h => sub_eq_zero.mp h)
  have hB : B ≠ 0 := by
    intro h
    apply hn
    apply analyticOrderAt_eq_top.mpr
    filter_upwards [he] with t he
    exact sq_eq_zero_iff.mp (by simpa [h] using he)
  obtain ⟨m,hm⟩ := ENat.ne_top_iff_exists.mp hn
  obtain ⟨k,_,hk⟩ := order_value hg B hB
  have he' : (deriv g)^2 =ᶠ[𝓝 0] (fun t => B.eval (g t)) := he
  have h := analyticOrderAt_congr he'
  rw [analyticOrderAt_pow hg.deriv,hk,←ha,←hm,nsmul_eq_mul] at h
  have hh : 2*m = k*(m+1) := by exact_mod_cast h
  have hl : k < 2 := by
    by_contra! hl
    have := Nat.mul_le_mul_right (m+1) hl
    omega
  have hv' : m+1 ≤ 2 := by interval_cases k <;> omega
  rw [←ha,←hm]
  exact_mod_cast hv'

theorem order_poly_two (hf : AnalyticAt ℂ f 0) (hd : analyticOrderAt (fun t => f t - f 0) 0 ≤ 2)
    (p : Polynomial ℂ) (hp : p ≠ 0) :
    analyticOrderAt (fun t => p.eval (f t)) 0 ≤ ((2*p.natDegree : ℕ) : ℕ∞) := by
  obtain ⟨k,hk,h⟩ := order_value hf p hp
  rw [h,Nat.cast_mul,Nat.cast_ofNat,mul_comm]
  exact mul_le_mul' hd (by exact_mod_cast hk)

section
variable {A B : Polynomial ℂ} {P : Bivar} {D : ℕ}
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
include hf hg

def limit (D : ℕ) := 2*((3*D+3)*(2*D+3))+1

theorem order_irred_mixed (hd : analyticOrderAt (fun t => g t - g 0) 0 ≤ 2) (hi : Irreducible P) (hp : 0 < P.natDegree)
    (hn : ¬ P ∣ tangency A B P) (ha : A.natDegree ≤ 3) (hb : B.natDegree ≤ 3) (hk : size P ≤ D)
    (h : ∀ᶠ t in 𝓝 0, (deriv f t)^2 = A.eval (f t) ∧ (deriv g t)^2 = B.eval (g t)) :
    ord f g P ≤ (limit D : ℕ∞) := by
  have ha' : AnalyticAt ℂ (pull f g P) 0 := analyticAt_value hf hg P
  by_cases he : pull f g P 0 = 0
  swap
  · rw [ord,ha'.analyticOrderAt_eq_zero.mpr he];exact zero_le
  let R := tangency A B P
  have hl : analyticOrderAt (deriv (pull f g P)) 0 + 1 = ord f g P := by
    simpa only [he,sub_zero,ord] using ha'.analyticOrderAt_deriv_add_one
  have hq : analyticOrderAt (deriv (pull f g P)) 0 ≤ ord f g (C (P.resultant R)) :=
    (le_min (by rw [← hl];exact le_self_add) (order_tangency hf hg P h)).trans (order_resultant hf hg P R hp)
  rw [ord,pull_C] at hq
  have hc := hq.trans (order_poly_two hg hd (P.resultant R) (resultant_nonzero hi hp hn))
  have hR : R.natDegree ≤ 2*D+3 ∧ innerDegree R ≤ 2*D+3 := degree_tangency ha hb hk
  unfold size at hk
  have ht : (P.resultant R).natDegree ≤ (3*D+3)*(2*D+3) :=
    (degree_resultant P R (by omega) hR.2).trans (Nat.mul_le_mul_right _ (by omega))
  rw [← hl,limit,Nat.cast_add,Nat.cast_one]
  exact add_le_add (hc.trans (by exact_mod_cast Nat.mul_le_mul_left 2 ht)) le_rfl

end
section

variable {A B : Polynomial ℂ} (ha : A.natDegree ≤ 3) (hb : B.natDegree ≤ 3)
    (ht : ∀ P : Bivar, Irreducible P → 0 < P.natDegree → 0 < innerDegree P → ¬ P ∣ tangency A B P)
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (hu : deriv f 0 ≠ 0) (hv : analyticOrderAt (fun t => g t - g 0) 0 ≤ 2)
    (he : ∀ᶠ t in 𝓝 0, (deriv f t)^2 = A.eval (f t) ∧ (deriv g t)^2 = B.eval (g t))
include ha hb ht hf hg hu hv he

theorem order_irred (D : ℕ) {P : Bivar} (hi : Irreducible P) (hd : size P ≤ D) :
    ord f g P ≤ (limit D : ℕ∞) := by
  have hl : D ≤ limit D := by unfold limit;ring_nf;omega
  rcases eq_zero_or_pos P.natDegree with hp | hp
  · let q := P.coeff 0
    have hq : P = C q := eq_C_of_natDegree_eq_zero hp
    have hn : q ≠ 0 := fun hz => hi.ne_zero (by rw [hq,hz,map_zero])
    have hq' : 2*q.natDegree ≤ limit D := by
      have hx := degree_le_inner P 0
      unfold q limit size at *
      ring_nf
      omega
    rw [ord,hq,pull_C]
    exact (order_poly_two hg hv q hn).trans (by exact_mod_cast hq')
  rcases eq_zero_or_pos (innerDegree P) with hj | hj
  · obtain ⟨q,hq⟩ := constant_inner hj
    have hn : q ≠ 0 := fun hz => hi.ne_zero (by rw [hq,hz,Polynomial.map_zero])
    have hq' : q.natDegree ≤ limit D := by
      have h₀ : P.natDegree ≤ limit D := (Nat.le_add_right ..).trans (hd.trans hl)
      rwa [hq,natDegree_map] at h₀
    rw [ord,hq,pull_map_C]
    exact (order_poly hf hu q hn).trans (by exact_mod_cast hq')
  exact order_irred_mixed hf hg hv hi hp (ht P hi hp hj) ha hb hd he

theorem order_factors (D : ℕ) (P : Bivar) (hp : P ≠ 0) (hd : size P ≤ D) :
    ord f g P ≤ ((size P * limit D : ℕ) : ℕ∞) := by
  induction P using WfDvdMonoid.induction_on_irreducible with
  | zero => contradiction
  | unit p h =>
    have hz : pull f g p 0 ≠ 0 := (h.map (eval₂RingHom (evalRingHom (g 0)) (f 0))).ne_zero
    have ha' : AnalyticAt ℂ (pull f g p) 0 := analyticAt_value hf hg p
    rw [ord,ha'.analyticOrderAt_eq_zero.mpr hz]
    exact zero_le
  | mul p q hn hi ih =>
    rw [size_mul hi.ne_zero hn] at hd
    have h₁ := order_irred ha hb ht hf hg hu hv he D hi (show size q ≤ D by omega)
    have hk : limit D ≤ size q * limit D := Nat.le_mul_of_pos_left _ (positive_size hi.ne_zero hi.not_isUnit)
    rw [ord_mul hf hg,size_mul hi.ne_zero hn,add_mul,Nat.cast_add]
    exact add_le_add (h₁.trans (by exact_mod_cast hk)) (ih hn (by omega))

end

/-- A uniform polynomial bound, assuming that there is no mixed
irreducible relation tangent to the two cubic differential equations. -/
theorem multiplicity_bound (A B : Polynomial ℂ) (ha : A.natDegree ≤ 3) (hb : B.natDegree ≤ 3)
    (ht : ∀ P : Bivar, Irreducible P → 0 < P.natDegree → 0 < innerDegree P → ¬ P ∣ tangency A B P)
    (f g : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (hu : deriv f 0 ≠ 0) (hv : analyticOrderAt (fun t => g t - g 0) 0 ≤ 2)
    (he : ∀ᶠ t in 𝓝 0, (deriv f t)^2 = A.eval (f t) ∧ (deriv g t)^2 = B.eval (g t))
    (D : ℕ) (Q : Bivar) (hn : Q ≠ 0) (hQ : Q.natDegree ≤ D) (hQ' : innerDegree Q ≤ D) :
    ∃ k ≤ (D+2)^6, iteratedDeriv k (fun t => value Q (f t) (g t)) 0 ≠ 0 := by
  have hd : size Q ≤ 2*D := by unfold size;omega
  have h := order_factors ha hb ht hf hg hu hv he (2*D) Q hn hd
  have h₀ : size Q * limit (2*D) ≤ (D+2)^6 :=
    (Nat.mul_le_mul_right _ hd).trans (by unfold limit;ring_nf;omega)
  have h' : ord f g Q < (↑((D+2)^6+1 : ℕ) : ℕ∞) := h.trans_lt (by exact_mod_cast Nat.lt_succ_of_le h₀)
  by_contra! hz
  exact h'.not_ge ((natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (analyticAt_value hf hg Q)).mpr
    fun k hk => hz k (Nat.lt_succ_iff.mp hk))
end
end ZilberPink.Schneider.Ramified
