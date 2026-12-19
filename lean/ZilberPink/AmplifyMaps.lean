import ZilberPink.AmplifyOffsets
import ZilberPink.PeriodSquareRank

/-!
# Regular maps from a principal line open to the Legendre line
-/

namespace ZilberPink.Coordinates.AffinePrincipal

open Set Function MvPolynomial PrimeChart Legendre
noncomputable section
namespace Amplify

variable {n : ℕ} (b : ℕ)

variable (h : cut b n ≠ 0)

abbrev base := obj (rationalMap 1 (cut b n)) (rationalMap_ne h)

def translate (i : Fin n) (x : (base b h).X) : AffineLine.Space twice :=
  AffineLine.of (val b i (back _ x).val) (by simpa [twice] using (mem b _).mp (back _ x).property i)

theorem regular (i : Fin n) : (base b h).M.RegularInCharts PeriodSquare.L (translate b h i) := by
  intro x
  let p := rationalMap 1 (cut b n)
  refine ⟨univ,(0 : Fin 2),0,![1,X (1 : Fin 2) + C (shift b i : ℂ)],fun _ => 1,isOpen_univ,mem_univ _,fun y _ =>
    ⟨nonzero p y,one_ne_zero,fun k => ?_⟩⟩
  rw [AffineLine.chart_zero]
  fin_cases k
  · simp
  · change MvPolynomial.eval ((model p).chart 0 y) 1 ≠ 0 ∧
      (model p).chart 0 y 1 + (shift b i : ℂ) = MvPolynomial.eval ((model p).chart 0 y) (X 1 + C (shift b i : ℂ)) /
        MvPolynomial.eval ((model p).chart 0 y) 1
    simp

def sample (i : Fin n) (c : ℤ) (hc : c = 2 ∨ c = 3) : (base b h).X :=
  into _ ⟨witness b i c,mem_witness b i c hc⟩

theorem coord_sample (i j : Fin n) (c : ℤ) (hc : c = 2 ∨ c = 3) :
    AffineLine.coord (translate b h j (sample b h i c hc)) = val b j (witness b i c) := by
  change val b j (back _ (into _ _)).val = _
  rw [back_into]

theorem nonconstant (i : Fin n) : ∃ x y, translate b h i x ≠ translate b h i y := by
  refine ⟨sample b h i 2 (Or.inl rfl),sample b h i 3 (Or.inr rfl),fun he => ?_⟩
  have ht := congrArg AffineLine.coord he
  rw [coord_sample,coord_sample,val_witness,val_witness] at ht
  norm_num at ht

theorem separate (i j : Fin n) (hne : i ≠ j) :
    ∃ x, AffineLine.coord (translate b h i x) ∈ exceptional ∧ AffineLine.coord (translate b h j x) ∉ exceptional := by
  refine ⟨sample b h i 2 (Or.inl rfl),?_⟩
  rw [coord_sample,coord_sample,exceptional_witness_iff,exceptional_witness_iff]
  exact ⟨rfl,hne⟩

end Amplify
end
end ZilberPink.Coordinates.AffinePrincipal
