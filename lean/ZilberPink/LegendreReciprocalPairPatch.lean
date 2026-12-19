import ZilberPink.LegendreReciprocalPatch

/-!
# Arithmetic coordinates of the original reciprocal pair
-/

namespace ZilberPink.Legendre.Reciprocal

open Set Function Coordinates AffineLine Fuchsian HodgeSum
noncomputable section

variable {m : ℕ} {x : Line} (L : (model poles).ImmersedPlot (whole Line) x m)

private theorem residues (i j : Fin 2) :
    IsAlgebraic ℚ (residueZero i j) ∧ IsAlgebraic ℚ (residueOne i j) := by
  have ha : IsAlgebraic ℚ (-1:ℂ) := isAlgebraic_one.neg
  have hb : IsAlgebraic ℚ (1/4:ℂ) := by simpa using (isAlgebraic_algebraMap (A := ℂ) (1/4:ℚ))
  fin_cases i <;> fin_cases j
  · exact ⟨isAlgebraic_zero,isAlgebraic_zero⟩
  · exact ⟨isAlgebraic_zero,hb⟩
  · exact ⟨ha,isAlgebraic_zero⟩
  exact ⟨isAlgebraic_zero,isAlgebraic_one⟩

theorem coefficients_regular (i j : Fin (2+2)) :
    RegularOverAlgebraics ((model poles).chart L.j ∘ L.g) (fun t => coefficients (coord (L.g t)) i j) := by
  let w := (model poles).chart L.j ∘ L.g
  have ha (a b : ℂ) (ha : a ∈ poles) (hb : b ∈ poles) (i j : Fin 2) :
      RegularOverAlgebraics w (fun t => affineSystem a b (coord (L.g t)) i j) :=
    (regular_pole L ha (residues i j).1).add (regular_pole L hb (residues i j).2)
  have hb (i j : Fin 2) : RegularOverAlgebraics w (fun t => rightSystem (coord (L.g t)) i j) :=
    (ha (1/2) 2 (by simp [poles]) (by simp [poles]) i j).add
      (regular_pole L (q := -1) (by simp [poles]) ((residues i j).1.add (residues i j).2).neg)
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    simp only [coefficients,block_ll,block_lr,block_rl,block_rr]
  · exact ha 0 1 (by simp [poles]) (by simp [poles]) _ _
  · exact regular_constant isAlgebraic_zero
  · exact regular_constant isAlgebraic_zero
  exact hb _ _

theorem pairRealization_filtration (u : Line) (p : ℤ) :
    pairRealization.filtration u p = step system.label 1 p :=
  leftRealization.directSum_standard rightRealization rfl u p
    (left.affineRealization_filtration left_ends u p) (rightRealization_filtration u p)

def pairPatch : system.ArithmeticPatch L := by
  have h (i j : Fin 4) : IsAlgebraic ℚ ((1:Mat 4) i j) := by
    rw [Matrix.one_apply]
    split_ifs
    · exact isAlgebraic_one
    exact isAlgebraic_zero
  exact pairRealization.arithmeticPatch L 1 (by simp) h pairRealization_filtration (coefficients_regular L)

end
end ZilberPink.Legendre.Reciprocal
