import ZilberPink.IsogenyHeightWeil
import ZilberPink.CMHeightGrade
import Mathlib.Tactic.Module

/-!
# Three different purely imaginary slopes give both elementary matrices

After multiplying by the slope the elliptic grading has a constant
entry and a quadratic entry. The grading of the fixed second
summand only contributes to the linear coefficient.
-/

namespace ZilberPink.Legendre.NeatMarker

open Coordinates UpperCharts HodgeSum
noncomputable section

variable {r : ℕ}

private theorem coefficients {V : Type} [AddCommGroup V] [Module ℂ V]
    (L : Submodule ℂ V) (A B C : V) {x y z : ℂ} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : x^2 • A + x • B + C ∈ L) (hy : y^2 • A + y • B + C ∈ L)
    (hz : z^2 • A + z • B + C ∈ L) : A ∈ L ∧ C ∈ L := by
  have hdiff (t : ℂ) (ht : x ≠ t) (hu : t^2 • A + t • B + C ∈ L) : (x+t) • A + B ∈ L := by
    apply (Submodule.smul_mem_iff _ (sub_ne_zero.mpr ht)).mp
    rw [show (x-t) • ((x+t) • A + B) = (x^2 • A + x • B + C) - (t^2 • A + t • B + C) by module]
    exact L.sub_mem hx hu
  have h₁ := hdiff y hxy hy
  have h₂ := hdiff z hxz hz
  have hA : A ∈ L := by
    apply (Submodule.smul_mem_iff _ (sub_ne_zero.mpr hyz)).mp
    rw [show (y-z) • A = ((x+y) • A + B) - ((x+z) • A + B) by module]
    exact L.sub_mem h₁ h₂
  have hB : B ∈ L := by simpa using L.sub_mem h₁ (L.smul_mem (x+y) hA)
  have hs := L.sub_mem hx (L.add_mem (L.smul_mem (x^2) hA) (L.smul_mem x hB))
  rw [add_sub_cancel_left] at hs
  exact ⟨hA,hs⟩

def E : Mat 2 := !![0,1;0,0]
def F : Mat 2 := !![0,0;1,0]

def joint (a : Fin r → ℤ) (B : Mat r) (z : ℂ) :=
  pointGroup 1 (Fin.append label a) (block (splitting z) B)

theorem joint_basis {B : Mat r} (hB : B.det ≠ 0) {z : ℂ} (hz : 0 < z.im) :
    (block (splitting z) B).det ≠ 0 := by
  rw [block_det]
  exact mul_ne_zero (polarized hz).basis hB

theorem rational_joint (a : Fin r → ℤ) {B : Mat r} (hB : B.det ≠ 0) {z : ℂ} (hz : 0 < z.im) :
    RationalGroup (joint a B z) := rational_pointGroup _ _ _ (joint_basis hB hz)

private theorem imaginary_grade {z : ℂ} (hz : 0 < z.im) (he : star z = -z) :
    z • grade 1 label (splitting z) = z^2 • E + F := by
  have h := IsogenyHeight.scaled_grade hz
  rw [he] at h
  ext i j
  have h' := congrFun (congrFun h i) j
  fin_cases i <;> fin_cases j <;> simp [E,F,-mul_eq_zero] at h' ⊢ <;> linear_combination h'/2

theorem axes_of_three {G : Set (Mat (2+r))} (hG : RationalGroup G)
    (a : Fin r → ℤ) {B : Mat r} (hB : B.det ≠ 0)
    {x y z : ℂ} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (h : ∀ t ∈ ({x,y,z} : Set ℂ), 0 < t.im ∧ star t = -t ∧ joint a B t = G) :
    block E (0 : Mat r) ∈ lieSpace hG ∧ block F (0 : Mat r) ∈ lieSpace hG := by
  let T := grade 1 a B
  have hf (t : ℂ) (ht : t ∈ ({x,y,z} : Set ℂ)) :
      t^2 • block E 0 + t • block 0 T + block F 0 ∈ lieSpace hG := by
    obtain ⟨hp,he,hg⟩ := h t ht
    have hu := grade_mem_lie 1 (Fin.append label a) (block (splitting t) B) (joint_basis hB hp)
    rw [CM.grade_block _ _ _ (polarized hp).basis hB] at hu
    change block _ T ∈ lie (joint a B t) at hu
    rw [hg] at hu
    have heq : t • block (grade 1 label (splitting t)) T =
        t^2 • block E 0 + t • block 0 T + block F 0 := by
      ext i j
      induction i using Fin.addCases <;> induction j using Fin.addCases <;> simp
      exact congrFun (congrFun (imaginary_grade hp he) _ ) _
    rw [← heq]
    exact (lieSpace hG).smul_mem t hu
  exact coefficients _ _ _ _ hxy hxz hyz (hf x (by simp)) (hf y (by simp)) (hf z (by simp))

end
end ZilberPink.Legendre.NeatMarker
