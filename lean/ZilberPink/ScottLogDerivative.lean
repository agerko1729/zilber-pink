import ZilberPink.LinearDetector
import ZilberPink.HiggsScalarLogarithm

/-! A field derivation and the tangent of a real curve agree on every tensor coordinate. -/

namespace ZilberPink.ScottLog

open Coordinates Tensor
noncomputable section

variable {r m k : ℕ} {δ : ArithmeticDerivation}

def Realizes (δ : ArithmeticDerivation) (f : ℝ → ℂ) (x : ℂ) : Prop :=
  f 0 = x ∧ HasDerivAt f (δ x) 0

namespace Realizes

theorem const {x : ℂ} (h : δ x = 0) : Realizes δ (fun _ => x) x :=
  ⟨rfl,h.symm ▸ hasDerivAt_const (0:ℝ) x⟩

theorem add {f g : ℝ → ℂ} {x y : ℂ} (h : Realizes δ f x) (j : Realizes δ g y) :
    Realizes δ (fun t => f t + g t) (x+y) :=
  ⟨congrArg₂ (· + ·) h.1 j.1,by rw [map_add];exact h.2.fun_add j.2⟩

theorem mul {f g : ℝ → ℂ} {x y : ℂ} (h : Realizes δ f x) (j : Realizes δ g y) :
    Realizes δ (fun t => f t * g t) (x*y) := by
  refine ⟨congrArg₂ (· * ·) h.1 j.1,(h.2.fun_mul j.2).congr_deriv ?_⟩
  rw [h.1,j.1,δ.leibniz,smul_eq_mul,smul_eq_mul]
  ring

variable {I : Type} (s : Finset I) {f : I → ℝ → ℂ} {v : I → ℂ} (h : ∀ i, Realizes δ (f i) (v i))

include h in
theorem prod : Realizes δ (fun t => ∏ i ∈ s, f i t) (∏ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (x:=1) (δ:=δ) (by simp)
  | insert i s hi ih => simpa only [Finset.prod_insert hi] using (h i).mul ih

include h in
theorem sum : Realizes δ (fun t => ∑ i ∈ s, f i t) (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (x:=0) (δ:=δ) (by simp)
  | insert i s hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih

variable {F : ℝ → Mat r} {A : Mat r}

theorem tensor (h : ∀ i j, Realizes δ (fun t => F t i j) (A i j)) (i j : Word r m k) :
    Realizes δ (fun t => rho m k (F t) i j) (rho m k A i j) := by
  have hp (s t : Option (Fin r)) : Realizes δ (fun u => pad (F u) s t) (pad A s t) := by
    cases s <;> cases t
    · exact const (x:=1) (by simp)
    · exact const (x:=0) (by simp)
    · exact const (x:=0) (by simp)
    · exact h _ _
  have hb (s t : Slot r m × Slot r m) :
      Realizes δ (fun u => Stack.block (act m (F u)) s t) (Stack.block (act m A) s t) := by
    unfold Stack.block
    split
    · exact prod Finset.univ (fun l => hp (s.1 l) (t.1 l))
    · exact const (by simp)
  exact prod Finset.univ (fun l => hb (i l) (j l))

theorem flow (hA : A.det ≠ 0) (i j : Fin r) :
    Realizes δ (fun t => (expFlow (δ.logMatrix A) t * A) i j) (A i j) := by
  refine ⟨by simp only [expFlow_zero,one_mul],?_⟩
  have he : δ.logMatrix A * A = δ.mat A := by
    rw [ArithmeticDerivation.logMatrix,Matrix.mul_assoc,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hA),mul_one]
  change HasDerivAt _ (δ.mat A i j) _
  rw [←he]
  simp only [Matrix.mul_apply]
  exact HasDerivAt.fun_sum fun l _ => (expFlow_deriv (δ.logMatrix A) i l).mul_const (A l j)

end Realizes

end
end ZilberPink.ScottLog
