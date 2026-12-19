import ZilberPink.FrameTaylorShift

namespace ZilberPink.CauchyJet

open Set Function Filter
open scoped Topology
noncomputable section


open Metric

open FrameTaylor
variable {I : Type} [Fintype I] [DecidableEq I] {d l : ℕ}

private theorem binomial (a t : ℂ) {n : ℕ} (hn : n < l) :
    ∑ i : Fin l, t^i.val * ((n.choose i.val:ℂ) * a^(n-i.val)) = (a+t)^n := by
  let f := fun i => t^i*((n.choose i:ℂ)*a^(n-i))
  change (∑ i : Fin l, f i.val) = _
  rw [Fin.sum_univ_eq_sum_range f l,← Finset.sum_subset (f := f) (Finset.range_mono hn) (fun j _ hj => by
    rw [Finset.mem_range] at hj
    simp [f,Nat.choose_eq_zero_of_lt (by omega : n < j)])]
  rw [add_comm a,add_pow]
  exact Finset.sum_congr rfl fun _ _ => by unfold f;ring

/-- Longer truncations translate a polynomial exactly. -/
theorem polynomial_shift (v : Modes I d → ℂ) (p q t : ℂ) (hd : d ≤ l) :
    polynomial ((shift I p q d l).mulVec v) t = polynomial v (q-p+t) := by
  funext k
  have he (i : Fin l) : (shift I p q d l).mulVec v (i,k) =
      ∑ j : Fin d, (j.val.choose i.val:ℂ)*(q-p)^(j.val-i.val)*v (j,k) := by
    unfold Matrix.mulVec dotProduct
    rw [Fintype.sum_prod_type]
    simp [shift]
  unfold polynomial
  simp only [he,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [← mul_assoc]
  rw [← Finset.sum_mul]
  simp only [mul_assoc]
  rw [binomial _ _ (j.isLt.trans_le hd)]

theorem shift_twice (p q : ℂ) (hd : d ≤ l) (v : Modes I d → ℂ) :
    (shift I q p l d).mulVec ((shift I p q d l).mulVec v) = v := by
  rw [shift_read]
  simp only [polynomial_shift _ _ _ _ hd,show ∀ t : ℂ, q-p+(p-q+t) = t by intro;ring]
  exact read_polynomial v

end
end ZilberPink.CauchyJet
