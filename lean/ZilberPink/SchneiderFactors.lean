import ZilberPink.SchneiderContact

/-!
# Adding contact orders over irreducible factors
-/

namespace ZilberPink.Schneider

open Legendre.AtInfinity Legendre.CuspBalance Polynomial Filter
open scoped Topology
noncomputable section

variable {A B : Polynomial ℂ} (ha : A.natDegree ≤ 3) (hb : B.natDegree ≤ 3)
    (ht : ∀ P : Bivar, Irreducible P → 0 < P.natDegree → 0 < innerDegree P → ¬ P ∣ tangency A B P)
    {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (hu : deriv f 0 ≠ 0) (hv : deriv g 0 ≠ 0)
    (he : ∀ᶠ t in 𝓝 0, (deriv f t)^2 = A.eval (f t) ∧ (deriv g t)^2 = B.eval (g t))
include ha hb ht hf hg hu hv he

theorem order_irred (D : ℕ) {P : Bivar} (hi : Irreducible P) (hd : size P ≤ D) :
    ord f g P ≤ (limit D : ℕ∞) := by
  have hl : D ≤ limit D := by unfold limit;ring_nf;omega
  rcases eq_zero_or_pos P.natDegree with hp | hp
  · let q := P.coeff 0
    have hq : P = C q := eq_C_of_natDegree_eq_zero hp
    have hn : q ≠ 0 := fun hz => hi.ne_zero (by rw [hq,hz,map_zero])
    have hq' : q.natDegree ≤ limit D := (degree_le_inner P 0).trans ((Nat.le_add_left ..).trans (hd.trans hl))
    rw [ord,hq,pull_C]
    exact (order_poly hg hv q hn).trans (by exact_mod_cast hq')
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
end ZilberPink.Schneider
