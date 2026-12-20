import ZilberPink.PlaneComparisonPresentation

/-!
# Bounded sections of the split extension

Column j is a section of the extension twisted by minus
the j-th splitting degree. Every column is independent
of all the other choices.
-/

namespace ZilberPink.Fuchsian.FilteredLine.SectionJets

open Matrix Coordinates PlaneFlag
noncomputable section

variable {r : ℕ} {a : Fin r → ℤ} {Q R : PolMat r}

def sections (a : Fin r → ℤ) : Submodule ℂ (PolMat r) where
  carrier := {U | ∀ i j (n : ℕ), a i - a j < n → (U i j).coeff n = 0}
  zero_mem' := fun _ _ _ _ => Polynomial.coeff_zero _
  add_mem' h k i j n hn := by rw [Matrix.add_apply,Polynomial.coeff_add,h i j n hn,k i j n hn,add_zero]
  smul_mem' c _ h i j n hn := by rw [Matrix.smul_apply,Polynomial.coeff_smul,h i j n hn,smul_zero]

theorem mem_sections : Q ∈ sections a ↔ ∀ i j, Q i j ≠ 0 → ((Q i j).natDegree:ℤ) ≤ a i - a j := by
  constructor
  · intro h i j hn
    by_contra! ht
    exact Polynomial.leadingCoeff_ne_zero.mpr hn (h i j _ ht)
  intro h i j n hn
  by_cases hz : Q i j = 0
  · rw [hz,Polynomial.coeff_zero]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt (by have := h i j hz; omega)

theorem one_mem (a : Fin r → ℤ) : (1 : PolMat r) ∈ sections a := by
  apply mem_sections.mpr
  intro i j
  by_cases h : i = j <;> simp [Matrix.one_apply,h]

theorem map_mem (σ : ArithmeticAut) (h : Q ∈ sections a) : mapPol σ Q ∈ sections a := by
  intro i j n hn
  rw [mapPol,Polynomial.coeff_map,h i j n hn,map_zero]

theorem mul_mem (h : Q ∈ sections a) (k : R ∈ sections a) : Q*R ∈ sections a := by
  intro i j n hn
  rw [Matrix.mul_apply,Polynomial.finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro l _
  by_cases hu : Q i l = 0
  · rw [hu,zero_mul,Polynomial.coeff_zero]
  by_cases hv : R l j = 0
  · rw [hv,mul_zero,Polynomial.coeff_zero]
  apply Polynomial.coeff_eq_zero_of_natDegree_lt
  have h₁ := mem_sections.mp h i l hu
  have h₂ := mem_sections.mp k l j hv
  have h₃ : (Q i l * R l j).natDegree ≤ (Q i l).natDegree + (R l j).natDegree := Polynomial.natDegree_mul_le
  omega

theorem degreeLE {d : ℕ} (h : ∀ i j, a i - a j ≤ d) (hq : Q ∈ sections a) : DegreeLE Q d := by
  intro i j
  by_cases hn : Q i j = 0
  · simp [hn]
  exact_mod_cast (mem_sections.mp hq i j hn).trans (h i j)

end
end ZilberPink.Fuchsian.FilteredLine.SectionJets
