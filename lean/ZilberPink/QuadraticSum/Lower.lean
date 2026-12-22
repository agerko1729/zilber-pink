import ZilberPink.QuadraticSum.Products
import ZilberPink.QuadraticSum.Nonnegative
import ZilberPink.QuadraticSum.Removal

/-!
# A Siegel lower bound for the negative Jacobi characters

Use the usual exceptional-zero dichotomy at a fixed exponent.
In the exceptional case, fix one character with a zero. Use
four factors unless the two radicands give the same square
class. In that case the zero transfers by removing finitely
many Euler factors. The constant is ineffective.

For the classical theorem see C. L. Siegel,
[Über die Classenzahl quadratischer Zahlkörper](https://eudml.org/doc/205054).
Here the functions are the odd-denominator Jacobi characters of
negative integers and the proof uses finite real weighted sums.
-/

namespace ZilberPink.QuadraticSum
open Real Set
noncomputable section

private theorem properties {m : ℕ} (hm : 0 < m) : Quadratic (chi m) (8*m) := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hq : (1:ℝ) ≤ 8*m := by linarith
  have hb : Bounded (chi m) (8*m) := fun n => (chi_bounded hm n).trans (by linarith)
  have hf (n : ℕ) (_ : 0 < n) := conv_chi_nonneg m n
  exact ⟨hq,hb,chi_abs_le m,chi_one m,hf,L_pos_one (chi_abs_le m) hb hq hf
    (fun n hn => by simpa only [pow_two] using conv_chi_square m n hn)⟩

/-- The Jacobi character for −m is taken to be zero at even n. -/
private theorem lower_small (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 1/8) : ∃ A : ℝ, 0 < A ∧ ∀ {m : ℕ}, 0 < m →
    1 ≤ A*(8*(m:ℝ))^ε*L (chi m) 1 := by
  let b := 1-ε/64
  have hb : 0 < b := by unfold b;linarith
  have hb' : b < 1 := by unfold b;linarith
  by_cases hp : ∀ (m : ℕ), 0 < m → 0 ≤ L (chi m) b
  · obtain ⟨A,ha,h⟩ := one_factor (s:=b) hε hε' le_rfl hb'
    exact ⟨A,ha,fun {m} hm => h _ _ (properties hm) (hp m hm)⟩
  push Not at hp
  obtain ⟨k,hk,hn⟩ := hp
  have hg := properties hk
  have hc : ContinuousOn (L (chi k)) (Icc b 1) :=
    (continuous_L hg.bound).mono (fun _ hx => hb.trans_le hx.1)
  obtain ⟨s,⟨hs,ht⟩,hz⟩ := intermediate_value_Icc hb'.le hc ⟨hn.le,hg.pos.le⟩
  have ht' : s < 1 := lt_of_le_of_ne ht (by rintro rfl;exact hg.pos.ne' hz)
  obtain ⟨A,hA,hA'⟩ := one_factor hε hε' hs ht'
  obtain ⟨B,hB,hB'⟩ := four_factors hε' hs ht' hg hz
  refine ⟨max A B,lt_of_lt_of_le hA (le_max_left ..),fun {m} hm => ?_⟩
  have hf := properties hm
  have hh (T : ℝ) (hT : T ≤ max A B) :
      T*(8*(m:ℝ))^ε*L (chi m) 1 ≤ max A B*(8*(m:ℝ))^ε*L (chi m) 1 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hT (by positivity)) hf.pos.le
  by_cases h : IsSquare (m*k)
  · have hu := (L_zero_iff_of_square hm hk h hf.bound hg.bound (hb.trans_le hs)).mpr hz
    exact (hA' _ _ hf hu.ge).trans (hh A (le_max_left ..))
  have he : Bounded (chi m*chi k) ((8*(m:ℝ))*(8*k)) := fun n =>
    (chi_product_bounded hm hk h n).trans (by nlinarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) (Nat.cast_nonneg (α:=ℝ) k)])
  exact (hB' _ _ hf he (fun n _ => conv_four_nonneg m k n)).trans (hh B (le_max_right ..))

/-- The lower bound for all negative radicands, including imprimitive
characters. No numerical value of the constant is asserted. -/
theorem siegel (ε : ℝ) (hε : 0 < ε) : ∃ A : ℝ, 0 < A ∧ ∀ {m : ℕ}, 0 < m →
    1 ≤ A*(8*(m:ℝ))^ε*L (chi m) 1 := by
  obtain ⟨A,hA,h⟩ := lower_small (min ε (1/8)) (lt_min hε (by norm_num)) (min_le_right ..)
  refine ⟨A,hA,fun {m} hm => (h hm).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_exponent_le (properties hm).period_size (min_le_left ..)) hA.le) (properties hm).pos.le

end
end ZilberPink.QuadraticSum

/-!
# A lower bound on an unweighted divisor sum

On a square interval the hyperbola formula estimates the sum of
the convolution with the constant function by its linear main
term. A lower bound on the real Dirichlet sum at one makes this
main term dominate the error at a fixed power of the modulus.
-/

namespace ZilberPink.QuadraticSum

open Real Finset
noncomputable section

private theorem W_zero (f : ℕ → ℝ) (x : ℝ) :
    W f 0 x = ∑ n ∈ Icc 1 ⌊x⌋₊, f n := by simp [W]

private theorem unweighted_one (x : ℝ) : W 1 0 x = ⌊x⌋₊ := by
  simp [W_zero,Nat.card_Icc]

private theorem unweighted_mass {f : ℕ → ℝ} (h : ∀ n, |f n| ≤ 1) {x : ℝ} (hx : 0 ≤ x) :
    mass f 0 x ≤ x := by
  have hh : mass f 0 x ≤ W 1 0 x := W_mono (fun n _ => h n) _ _
  rw [unweighted_one] at hh
  exact hh.trans (Nat.floor_le hx)

private theorem unweighted_error {f : ℕ → ℝ} {q a : ℝ} (h : ∀ n, |f n| ≤ 1)
    (hb : Bounded f q) (hq : 1 ≤ q) (ha : 1 ≤ a) :
    |W (conv 1 f) 0 (a*a) - L f 1*(a*a)| ≤ 5*q*a := by
  have hp : 0 < a := zero_lt_one.trans_le ha
  have h₁ (x : ℝ) (hx : a ≤ x) : |W 1 0 x - (1*x^(1-(0:ℝ))+0)| ≤ 1 := by
    rw [sub_zero,rpow_one,one_mul,add_zero,unweighted_one,abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le (hp.le.trans hx)))]
    linarith only [Nat.lt_floor_add_one x]
  have h₂ (x : ℝ) (_ : a ≤ x) : |W f 0 x - 0| ≤ q := by
    rw [sub_zero,W_zero]
    exact hb _
  have h₃ := error_L hb (show 0 < (1:ℝ) by norm_num) ha
  have he := approximate 1 f hp h₁ h₂ h₃
  simp only [sub_zero,rpow_one,one_mul,mul_one,zero_mul,add_zero,abs_one,abs_zero,rpow_neg_one] at he
  have h₄ : a*a*(2*q*a⁻¹) = 2*q*a := by field_simp
  rw [h₄] at he
  have h₅ := unweighted_mass h hp.le
  have h₆ := unweighted_mass (f:=1) (fun _ => by simp) hp.le
  linarith only [he,h₅,mul_le_mul_of_nonneg_right h₆ (by positivity : 0 ≤ 2*q),
    le_mul_of_one_le_left hp.le hq]

/-- A square bounded by a fixed power of the modulus witnesses the
required lower bound for the unweighted convolution. -/
theorem large_sum_at (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 1) :
    ∃ (K : ℕ) (C : ℝ), 0 < C ∧ ∀ {m : ℕ}, 0 < m →
      ∃ X : ℕ, (8*m)^2 ≤ X ∧ X ≤ (8*m)^K ∧
        (X:ℝ) ≤ C*(m:ℝ)^ε*(∑ n ∈ Icc 1 X, conv 1 (chi m) n) := by
  obtain ⟨A,hA,h⟩ := siegel ε hε
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (10*A) (by norm_num : (1:ℝ)<2)
  refine ⟨(k+2)*2,2*A*(8:ℝ)^ε,by positivity,fun {m} hm => ?_⟩
  let q := 8*(m:ℝ)
  have hq : 2 ≤ q := by unfold q;exact_mod_cast (show 2 ≤ 8*m by omega)
  have hq' : 1 ≤ q := le_trans (by norm_num) hq
  let a := q^(k+2)
  have ha : 1 ≤ a := one_le_pow₀ hq'
  let X := (8*m)^((k+2)*2)
  have hX : (X:ℝ) = a*a := by simp only [X,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat,pow_mul,pow_two,a,q]
  refine ⟨X,Nat.pow_le_pow_right (by omega) (by omega),le_rfl,?_⟩
  have hb : Bounded (chi m) q := fun N => (chi_bounded hm N).trans (by unfold q;gcongr;norm_num)
  have hu := unweighted_error (chi_abs_le m) hb hq' ha
  let B := A*q^ε
  have hB : 0 < B := by unfold B;positivity
  have hl : 1 ≤ B*L (chi m) 1 := h hm
  have hlarge : 10*B*q ≤ a := calc
    _ = (10*A) * q^ε * q := by unfold B;ring
    _ ≤ (q^k)*q*q := by
      have h₁ := hk.le.trans (pow_le_pow_left₀ (by norm_num) hq k)
      have h₂ : q^ε ≤ q := by
        simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hq' hε'
      gcongr
    _ = a := by unfold a;rw [pow_add,pow_two,mul_assoc]
  have hv := mul_le_mul_of_nonneg_left (abs_le.mp hu).1 hB.le
  have hv' := mul_le_mul_of_nonneg_right hl (mul_self_nonneg a)
  have hv'' := mul_le_mul_of_nonneg_right hlarge (zero_le_one.trans ha)
  have hfin : a*a ≤ 2*B*W (conv 1 (chi m)) 0 (a*a) := by linarith only [hv,hv',hv'']
  have hscale : 2*B = 2*A*(8:ℝ)^ε*(m:ℝ)^ε := by
    unfold B q
    rw [mul_rpow (by norm_num) (Nat.cast_nonneg m)]
    ring
  rwa [←hX,W_zero,Nat.floor_natCast,hscale] at hfin

end
end ZilberPink.QuadraticSum
