import ZilberPink.CuspBalanceIndex
import ZilberPink.NodeHeckeRelation

/-!
# Comparing any two cusp orders using a dominant discriminant

Only the unweighted first discriminant is assumed maximal. Proportional
heights in a reduced second form bound its first coefficient. Otherwise
the squared weighted heights have a uniform positive gap.
-/

namespace ZilberPink.Legendre.CuspBranches

open Filter CM Delta Set CuspBalance
open scoped Topology
noncomputable section

def Matched (B : ℕ) (x y : ℂ) : Prop := ∃ k : ℕ, 0 < k ∧ k ≤ B ∧ Correspondence k x y

variable {B d e n m : ℕ} {x y : ℂ}

theorem Matched.symm (h : Matched B x y) : Matched B y x := by
  obtain ⟨k,hk,hb,ht⟩ := h
  exact ⟨k,hk,hb,Node.correspondence_symm hk ht⟩

theorem Matched.of_map (σ : ℂ ≃+* ℂ) (h : Matched B (σ x) (σ y)) : Matched B x y := by
  obtain ⟨k,hk,hb,ht⟩ := h
  exact ⟨k,hk,hb,(correspondence_map_iff hk σ _ _).mp ht⟩

theorem Matched.mono {D : ℕ} (h : Matched B x y) (hb : B ≤ D) : Matched D x y := by
  obtain ⟨k,hk,hb',ht⟩ := h
  exact ⟨k,hk,hb'.trans hb,ht⟩

private theorem form_match {a : ℕ} {b c : ℤ} {z : ℂ} (hz : CM.Equation m z a b c)
    (hn : 0 < n) (he : 0 < e) (hh : e^2*m = (d*a)^2*n) :
    Correspondence (4*d*e*a^2) (modulus n) (J z+768) := by
  have ha : 0 < a := by exact_mod_cast hz.pos
  have hpos : 0 < (CM.principal n).im := by simp [CM.principal]; positivity
  have hr : (e:ℝ)*Real.sqrt m = (d:ℝ)*a*Real.sqrt n := by
    rw [← sqrt_scaled,hh,sqrt_scaled,Nat.cast_mul]
  have hc : (e:ℂ)*(Real.sqrt m:ℂ) = (d:ℂ)*a*(Real.sqrt n:ℂ) := by exact_mod_cast hr
  let A : MatZ := !![2*d*a,-b*e-(a:ℤ)*d*(n%2:ℕ);0,2*a*e]
  have hA : A.det = (4*d*e*a^2:ℕ) := by simp [A,Matrix.det_fin_two]; ring
  have hf : frac A (CM.principal n) = z := by
    rw [hz.eq_root]
    have he' : (e:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr he.ne'
    have ha' : (a:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
    have hr' (k : ℕ) : ((↑k % 2 : ℤ) : ℂ) = (↑(k%2:ℕ) : ℂ) := by norm_cast
    simp [frac,row,A,CM.principal,formRoot,hr']
    field_simp
    linear_combination -Complex.I * hc
  exact ⟨_,hpos,rfl,A,hA,by rw [hf]⟩

def budget (d e : ℕ) : ℕ := 4*d*e*(2*e)^2

private theorem nat_abs_gap {i j : ℕ} (h : i ≠ j) : 1 ≤ |(i:ℝ) - j| := by
  rcases lt_or_gt_of_ne h with hl | hl
  · have h' : (i:ℝ)+1 ≤ j := by exact_mod_cast hl
    linarith [neg_le_abs ((i:ℝ)-j)]
  have h' : (j:ℝ)+1 ≤ i := by exact_mod_cast hl
  linarith [le_abs_self ((i:ℝ)-j)]

theorem squared_gap (hd : 0 < d) (he : 0 < e) (hn : 2 ≤ n) (hm : m ≤ n) {z : ℂ}
    (hz : z ∈ Points m) (h : ¬ Matched (budget d e) (modulus n) (J z+768)) :
    1 ≤ (2*(e:ℝ))^2 * |(d:ℝ)^2*n - ((e:ℝ)*(2*z.im))^2| := by
  obtain ⟨a,b,c,hz⟩ := hz
  lift a to ℕ using hz.pos.le
  have ha : 0 < a := by exact_mod_cast hz.pos
  have hh : (a:ℝ) * (2*z.im) = Real.sqrt m := by rw [hz.sqrt_eq,Int.cast_natCast]; ring
  have hE : 1 ≤ (2*(e:ℝ))^2 := by exact_mod_cast (show 1 ≤ (2*e)^2 from pow_pos (show 0 < 2*e by omega) 2)
  by_cases hle : a ≤ 2*e
  · have hne : (d*a)^2*n ≠ e^2*m := by
      intro heq
      apply h
      refine ⟨_,by positivity,?_,form_match hz (by omega) he heq.symm⟩
      unfold budget
      gcongr
    have hg := nat_abs_gap hne
    have h₁ : (↑((d*a)^2*n:ℕ):ℝ) - ↑(e^2*m:ℕ) = (a:ℝ)^2*((d:ℝ)^2*n - ((e:ℝ)*(2*z.im))^2) := by
      push_cast
      rw [← Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) m),← hh]
      ring
    rw [h₁,abs_mul,abs_of_nonneg (sq_nonneg _)] at hg
    exact hg.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.pow_le_pow_left hle 2) (abs_nonneg _))
  have hz' := hz.upper
  have hh' : 2*((e:ℝ)*(2*z.im)) ≤ Real.sqrt m := by
    rw [← hh,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.le_of_lt (lt_of_not_ge hle))) (by positivity)
  have hu := pow_le_pow_left₀ (show 0 ≤ 2*((e:ℝ)*(2*z.im)) by positivity) hh' 2
  rw [Real.sq_sqrt (by positivity)] at hu
  have h₁ : (m:ℝ) ≤ n := Nat.cast_le.mpr hm
  have h₂ : (2:ℝ) ≤ n := by exact_mod_cast hn
  have h₃ : (n:ℝ) ≤ (d:ℝ)^2*n := by exact_mod_cast Nat.le_mul_of_pos_left n (pow_pos hd 2)
  apply one_le_mul_of_one_le_of_one_le hE
  exact (show 1 ≤ (d:ℝ)^2*n - ((e:ℝ)*(2*z.im))^2 by nlinarith only [hu,h₁,h₂,h₃]).trans (le_abs_self _)

end
end ZilberPink.Legendre.CuspBranches
