import ZilberPink.BoundaryCMInverse

/-!
# Subpower estimates for arbitrary conjugates of a fixed algebraic polynomial
-/

namespace ZilberPink.Legendre.RealCM.Boundary

open Function Set Filter
open scoped Topology
noncomputable section

open CuspBalance Coordinates
variable {k : ℕ}

variable {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
include hm

theorem Small.sum {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℂ) (h : ∀ i ∈ s, Small m (f i)) :
    Small m (fun n => ∑ i ∈ s, f i n) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using Small.const hm 0
  | @insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using
      (h i (Finset.mem_insert_self ..)).add hm (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem Small.eval (σ : ℕ → ℂ ≃+* ℂ) (v : ℕ → Vec k) (q : Poly k) (ha : ∀ b, IsAlgebraic ℚ (q.coeff b))
    (h : ∀ i, Small m (fun n => σ n (v n i))) : Small m (fun n => σ n (MvPolynomial.eval (v n) q)) := by
  simp only [MvPolynomial.eval_eq',map_sum,map_mul,map_prod,map_pow]
  apply Small.sum hm
  intro b _
  exact (Small.conjugate hm σ (ha b)).mul (Small.prod hm _ _ (fun i _ => (h i).pow (b i)))

end
end ZilberPink.Legendre.RealCM.Boundary
