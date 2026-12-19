import ZilberPink.UpperChartsDefs
import ZilberPink.Constant
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The Hodge line of slope τ
-/

namespace ZilberPink.Coordinates

open Filter Set
open scoped Topology
noncomputable section

namespace UpperCharts

def label : Fin 2 → ℤ := ![1,0]
def frame (τ β : ℂ) : Mat 2 := !![τ, β; 1, 1]
def splitting (τ : ℂ) : Mat 2 := frame τ (star τ)
def form : Matrix (Fin 2) (Fin 2) ℚ := !![0,-1;1,0]

theorem det_frame (τ β : ℂ) : (frame τ β).det = τ - β := by
  simp [frame,Matrix.det_fin_two]

theorem first (τ β : ℂ) (v : Vec 2) : v ∈ piece label (frame τ β) 1 ↔ v 0 = τ * v 1 := by
  constructor
  · rintro ⟨u,hu,rfl⟩
    have hz := hu 1 (by simp [label])
    simp [frame,Matrix.mulVec,dotProduct,Fin.sum_univ_two,hz]
  · intro hv
    refine ⟨![v 1,0],?_,?_⟩
    · intro i hi
      fin_cases i <;> simp [label] at hi ⊢
    · funext i
      fin_cases i <;> simp [frame,Matrix.mulVec,dotProduct,Fin.sum_univ_two,hv]

theorem second (τ β : ℂ) (v : Vec 2) : v ∈ piece label (frame τ β) 0 ↔ v 0 = β * v 1 := by
  constructor
  · rintro ⟨u,hu,rfl⟩
    have hz := hu 0 (by simp [label])
    simp [frame,Matrix.mulVec,dotProduct,Fin.sum_univ_two,hz]
  · intro hv
    refine ⟨![0,v 1],?_,?_⟩
    · intro i hi
      fin_cases i <;> simp [label] at hi ⊢
    · funext i
      fin_cases i <;> simp [frame,Matrix.mulVec,dotProduct,Fin.sum_univ_two,hv]

theorem step_one (τ β : ℂ) (v : Vec 2) : v ∈ step label (frame τ β) 1 ↔ v 0 = τ*v 1 := by
  have he : {i | 1 ≤ label i} = {i | label i = 1} := by ext i;fin_cases i <;> simp [label]
  rw [step,he]
  exact first _ _ _

theorem piece_cases {B : Mat 2} {p : ℤ} {v : Vec 2} (hv : v ∈ piece label B p) :
    p = 1 ∨ p = 0 ∨ v = 0 := by
  by_cases h₁ : p = 1
  · exact Or.inl h₁
  by_cases h₀ : p = 0
  · exact Or.inr (Or.inl h₀)
  obtain ⟨u,hu,rfl⟩ := hv
  have hz : u = 0 := by
    funext i
    apply hu
    fin_cases i <;> simpa [label] using Ne.symm (by assumption)
  exact Or.inr (Or.inr (by rw [hz,Matrix.mulVec_zero]))

theorem step_full {B : Mat 2} (hB : B.det ≠ 0) {p : ℤ} (hp : p ≤ 0) : step label B p = univ := by
  apply eq_univ_of_forall
  intro v
  refine ⟨B⁻¹.mulVec v,fun i hi => ?_,?_⟩
  · apply False.elim
    apply hi
    fin_cases i <;> simp [label] <;> omega
  rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv B (isUnit_iff_ne_zero.mpr hB),Matrix.one_mulVec]

theorem step_high (B : Mat 2) {p : ℤ} (hp : 1 < p) : step label B p = {0} := by
  ext v
  constructor
  · rintro ⟨u,hu,rfl⟩
    have he : u = 0 := by
      funext i
      apply hu
      fin_cases i <;> simp [label] <;> omega
    simp [he]
  rintro rfl
  exact zero_in_columnSpace _ _

theorem same_steps {B C : Mat 2} (hB : B.det ≠ 0) (hC : C.det ≠ 0)
    (he : step label B 1 = step label C 1) (p : ℤ) : step label B p = step label C p := by
  rcases lt_trichotomy p 1 with h | rfl | h
  · rw [step_full hB (by omega),step_full hC (by omega)]
  · exact he
  · rw [step_high _ h,step_high _ h]

end UpperCharts

end
end ZilberPink.Coordinates
