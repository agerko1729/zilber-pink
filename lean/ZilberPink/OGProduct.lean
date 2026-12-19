import ZilberPink.OGConjugate

/-!
# Conjugating the product rule at a marked point
-/

namespace ZilberPink.OrbitDescent.Jet

open Matrix

variable {r h k : ℕ} {σ : ArithmeticAut} {A B : Frame r h} {C D : Frame h k}

def AnalyticEntries (A : Frame r h) : Prop :=
  ∀ i j, AnalyticAt ℂ (fun z => A z i j) 0

def ConjugateOrder (σ : ArithmeticAut) (A B : Frame r h) (n : ℕ) : Prop :=
  ∀ i j, σ (iteratedDeriv n (fun z => A z i j) 0) = iteratedDeriv n (fun z => B z i j) 0

theorem conjugate_product_order (n : ℕ)
    (ha : AnalyticEntries A) (hb : AnalyticEntries B)
    (hc : AnalyticEntries C) (hd : AnalyticEntries D)
    (hab : ∀ m ≤ n, ConjugateOrder σ A B m)
    (hcd : ∀ m ≤ n, ConjugateOrder σ C D m) :
    ConjugateOrder σ (fun z => A z * C z) (fun z => B z * D z) n := by
  intro i j
  simp only [mul_apply]
  rw [iteratedDeriv_fun_sum (f := fun t z => A z i t * C z t j)
      (fun t _ => ((ha i t).mul (hc t j)).contDiffAt),
    iteratedDeriv_fun_sum (f := fun t z => B z i t * D z t j)
      (fun t _ => ((hb i t).mul (hd t j)).contDiffAt), map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [iteratedDeriv_fun_mul (ha i t).contDiffAt (hc t j).contDiffAt,
    iteratedDeriv_fun_mul (hb i t).contDiffAt (hd t j).contDiffAt, map_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm' : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  rw [map_mul, map_mul, map_natCast, hab m hm' i t, hcd (n - m) (Nat.sub_le _ _) t j]

theorem conjugate_product (ha : AnalyticEntries A) (hb : AnalyticEntries B)
    (hc : AnalyticEntries C) (hd : AnalyticEntries D)
    (hab : ConjugateDerivatives σ A B) (hcd : ConjugateDerivatives σ C D) :
    ConjugateDerivatives σ (fun z => A z * C z) (fun z => B z * D z) :=
  fun n => conjugate_product_order n ha hb hc hd (fun m _ => hab m) (fun m _ => hcd m)

end ZilberPink.OrbitDescent.Jet
