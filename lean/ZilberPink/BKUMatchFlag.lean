import ZilberPink.BKUMatchFrame
import ZilberPink.MovingTestOpposite

/-!
# Fixed coordinate flags for two possibly different index lists
-/

namespace ZilberPink.CurveMatch

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates Fuchsian
open scoped Matrix.Norms.Frobenius
variable {r n : ℕ} {P Q : Finset ℂ} {A : ℂ → Mat r} {B : ℂ → Mat n}

variable {a : Fin r → ℤ} {b : Fin n → ℤ} {T M : Retract.Rect n r}

def Respects (a : Fin r → ℤ) (b : Fin n → ℤ) (T : Retract.Rect n r) := ∀ i j, b i < a j → T i j = 0

theorem respects_iff : Respects a b T ↔ ∀ p, T.mulVec '' step a 1 p ⊆ step b 1 p := by
  constructor
  · intro h p
    rintro _ ⟨v,hv,rfl⟩
    have hm : ∀ j, ¬ p ≤ a j → v j = 0 := by
      simpa using (mem_step_iff a 1 (by simp) _ _).mp hv
    apply (mem_step_iff b 1 (by simp) _ _).mpr
    intro i hi
    rw [inv_one,Matrix.one_mulVec]
    change ∑ j, T i j * v j = 0
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : p ≤ a j
    · rw [h i j ((lt_of_not_ge hi).trans_le hj),zero_mul]
    rw [hm j hj,mul_zero]
  intro h i j hij
  let v : Vec r := fun k => (1 : Mat r) k j
  have hv : v ∈ step a 1 (a j) := column_mem_step a 1 j
  have he := (mem_step_iff b 1 (by simp) _ _).mp (h _ ⟨v,hv,rfl⟩) i hij.not_ge
  rw [inv_one,Matrix.one_mulVec] at he
  change (T * (1 : Mat r)) i j = 0 at he
  simpa only [Matrix.mul_one] using he

theorem respects_derivative {F : ℂ → Retract.Rect n r} {x : ℂ} (h : HasDerivAt F M x)
    (hf : ∀ᶠ t in 𝓝 x, Respects a b (F t)) : Respects a b M := by
  intro i j hij
  have he : (fun t => F t i j) =ᶠ[𝓝 x] fun _ => 0 := hf.mono fun t ht => ht i j hij
  exact (Retract.derivative_entry h i j).unique ((hasDerivAt_const x _).congr_of_eventuallyEq he)

end
end ZilberPink.CurveMatch
