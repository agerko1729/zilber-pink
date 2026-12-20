import ZilberPink.SchneiderResultant
import ZilberPink.SchneiderDegreeTest
import ZilberPink.SchneiderOrder

/-!
# Bounding the contact order by the degree of a nonzero resultant
-/

namespace ZilberPink.Schneider

open Legendre.AtInfinity Legendre.CuspBalance Polynomial Filter
open scoped Topology
noncomputable section

variable {f g : ℂ → ℂ} {A B : Polynomial ℂ} {P : Bivar} {D : ℕ}
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
include hf hg

theorem order_resultant (P R : Bivar) (hp : 0 < P.natDegree) :
    min (ord f g P) (ord f g R) ≤ ord f g (C (P.resultant R)) := by
  obtain ⟨U,W,_,_,he⟩ := exists_mul_add_mul_eq_C_resultant P R le_rfl le_rfl (.inl hp.ne')
  rw [← he]
  refine le_trans ?_ (ord_add ..)
  rw [ord_mul hf hg,ord_mul hf hg]
  exact min_le_min le_self_add le_self_add

def limit (D : ℕ) := (3*D+3)*(2*D+3)+1

theorem order_irred_mixed (hd : deriv g 0 ≠ 0) (hi : Irreducible P) (hp : 0 < P.natDegree)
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
  have hc := hq.trans (order_poly hg hd (P.resultant R) (resultant_nonzero hi hp hn))
  have hR : R.natDegree ≤ 2*D+3 ∧ innerDegree R ≤ 2*D+3 := degree_tangency ha hb hk
  unfold size at hk
  have ht : (P.resultant R).natDegree ≤ (3*D+3)*(2*D+3) :=
    (degree_resultant P R (by omega) hR.2).trans (Nat.mul_le_mul_right _ (by omega))
  rw [← hl,limit,Nat.cast_add,Nat.cast_one]
  exact add_le_add (hc.trans (by exact_mod_cast ht)) le_rfl
end
end ZilberPink.Schneider
