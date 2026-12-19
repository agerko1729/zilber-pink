import ZilberPink.EulerEquivariant

/-!
# Algebraicity of the residues on the moving space

The four formal coefficients are independent of the pole positions.
To recover each coefficient separately we use the totalized rational
expression with a binary choice of poles and evaluate at one.
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates UpperCharts

variable {s : ℕ} (E : IntegralEmbedding ((2+2)*(2+2)) s)

private theorem eval_at_one {a b c d : ℂ}
    (ha : IsAlgebraic ℚ a) (hb : IsAlgebraic ℚ b) (hc : IsAlgebraic ℚ c) (hd : IsAlgebraic ℚ d)
    (i j : Fin s) : IsAlgebraic ℚ (movingSystem E a b c d 1 i j) := by
  apply algebraic_of_finite_orbit
  apply (finite_singleton (movingSystem E a b c d 1 i j)).subset
  rintro _ ⟨σ,rfl⟩
  have he := movingSystem_equivariant E ∅ ha hb hc hd σ 1 (by simp)
  rw [map_one] at he
  exact congrArg (fun T : Mat s => T i j) he.symm

theorem algebraic_residues (i j : Fin s) :
    IsAlgebraic ℚ (E.ad (LL residueZero) i j) ∧ IsAlgebraic ℚ (E.ad (LL residueOne) i j) ∧
    IsAlgebraic ℚ (E.ad (RR residueZero) i j) ∧ IsAlgebraic ℚ (E.ad (RR residueOne) i j) := by
  have h₀ : IsAlgebraic ℚ (0:ℂ) := isAlgebraic_zero
  have h₁ : IsAlgebraic ℚ (1:ℂ) := isAlgebraic_one
  have ha := eval_at_one E h₀ h₁ h₁ h₁ i j
  have hb := eval_at_one E h₁ h₀ h₁ h₁ i j
  have hc := eval_at_one E h₁ h₁ h₀ h₁ i j
  have hd := eval_at_one E h₁ h₁ h₁ h₀ i j
  simp only [movingSystem_residues,sub_zero,sub_self,inv_one,inv_zero,one_smul,zero_smul,add_zero,zero_add] at ha hb hc hd
  exact ⟨ha,hb,hc,hd⟩

end
end ZilberPink.Legendre
