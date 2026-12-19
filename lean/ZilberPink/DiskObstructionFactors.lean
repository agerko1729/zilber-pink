import ZilberPink.DiskObstructionGrowth
import Mathlib.Algebra.MvPolynomial.Nilpotent

/-!
# One linear estimate on irreducibles suffices

The coefficient of the height penalizes large
factors. The comparison on products costs
only a multiple of the total degree, even when
there are arbitrarily many repeated factors.
-/

namespace ZilberPink.Precision.DiskObstruction

open Polynomial
noncomputable section

open Coordinates Separation

variable {n : ℕ}

theorem factors (p : ZPoly n) (hp : p ≠ 0) :
    ∃ (k : ℕ) (f : Fin k → ZPoly n), (∀ i, f i ≠ 0 ∧ ((f i).totalDegree = 0 ∨ Irreducible (f i))) ∧
      ∏ i, f i = p ∧ ∑ i, (f i).totalDegree = p.totalDegree := by
  induction p using WfDvdMonoid.induction_on_irreducible with
  | zero => contradiction
  | unit p h =>
    have hd := (MvPolynomial.isUnit_iff_totalDegree_of_isReduced.mp h).2
    exact ⟨1,fun _ => p,fun _ => ⟨hp,Or.inl hd⟩,by simp,by simp⟩
  | mul p r h₁ hr ih =>
    obtain ⟨k,f,hf,he,hd⟩ := ih h₁
    refine ⟨k+1,Fin.cons r f,Fin.cases ⟨hr.ne_zero,Or.inr hr⟩ hf,?_,?_⟩
    · simp only [Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,he]
    simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,hd,MvPolynomial.totalDegree_mul_of_isDomain hr.ne_zero h₁]

def height (p : ZPoly n) : ℝ := Real.log (size (cast n p) 0 1)

def loss (p : ZPoly n) (t : Vec n) (H : ℝ) : ℝ := -Real.log (size (cast n p) t (Real.exp (-H)))

theorem height_nonneg {p : ZPoly n} (hp : p ≠ 0) : 0 ≤ height p := Real.log_nonneg (one_le_size hp)

theorem loss_le {H : ℝ} (hH : 2 ≤ H) {t : Vec n} (ht : ∀ i, ‖t i‖ ≤ Real.exp H) {p : ZPoly n} (hp : p ≠ 0) :
    loss p t H ≤ 4*n*p.totalDegree*H := by
  have hh := Real.log_le_log (Real.exp_pos _) (rough hH ht hp)
  rw [Real.log_exp] at hh
  unfold loss
  linarith

private theorem log_prod {k : ℕ} {p : ZPoly n} {f : Fin k → ZPoly n} (he : ∏ i, f i = p)
    (hd : ∑ i, (f i).totalDegree = p.totalDegree) {t : Vec n} {R : ℝ} (hr : 0 < R)
    (hp : 0 < size (cast n p) t R) (hf : ∀ i, 0 < size (cast n (f i)) t R) :
    ∑ i, Real.log (size (cast n (f i)) t R) ≤ 8*n*p.totalDegree + Real.log (size (cast n p) t R) := by
  have h := product_size Finset.univ (fun i => cast n (f i)) t hr (d:=p.totalDegree) (by simpa using hd.le)
  rw [← map_prod,he] at h
  have hh := Real.log_le_log (Finset.prod_pos (fun i _ => hf i)) h
  rw [Real.log_prod (fun i _ => (hf i).ne'),Real.log_mul (by positivity) hp.ne',Real.log_pow,Nat.cast_mul] at hh
  have h' := mul_le_mul_of_nonneg_left (Real.log_le_self (show (0:ℝ)≤8 by norm_num))
    (show 0 ≤ (n:ℝ)*p.totalDegree by positivity)
  linarith only [hh,h']

theorem linear_of_irreducible {H α β : ℝ} (hH : 2 ≤ H) {t : Vec n} (ht : ∀ i, ‖t i‖ ≤ Real.exp H)
    (hb : 0 ≤ β)
    (h : ∀ p : ZPoly n, Irreducible p → 0 < p.totalDegree → loss p t H ≤ α*p.totalDegree + β*height p)
    {p : ZPoly n} (hp : p ≠ 0) : loss p t H ≤ (8*n*(1+β)+α)*p.totalDegree + β*height p := by
  obtain ⟨k,f,hf,he,hd⟩ := factors p hp
  have h₁ := log_prod he hd zero_lt_one (zero_lt_one.trans_le (one_le_size hp))
    (fun i => zero_lt_one.trans_le (one_le_size (hf i).1))
  have h₂ := log_prod he hd (Real.exp_pos _) ((Real.exp_pos _).trans_le (rough hH ht hp))
    (fun i => (Real.exp_pos _).trans_le (rough hH ht (hf i).1))
  have hi (i : Fin k) : loss (f i) t H ≤ α*(f i).totalDegree + β*height (f i) := by
    rcases eq_or_ne (f i).totalDegree 0 with hj|hj
    · have hh := loss_le hH ht (hf i).1
      simp only [hj,Nat.cast_zero,mul_zero,zero_mul,zero_add] at hh ⊢
      exact hh.trans (mul_nonneg hb (height_nonneg (hf i).1))
    exact h _ ((hf i).2.resolve_left hj) (Nat.pos_of_ne_zero hj)
  have hh := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hi i)
  unfold loss height at hh ⊢
  rw [Finset.sum_neg_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,← Nat.cast_sum,hd] at hh
  linarith only [hh,mul_le_mul_of_nonneg_left h₁ hb,h₂]

end
end ZilberPink.Precision.DiskObstruction
