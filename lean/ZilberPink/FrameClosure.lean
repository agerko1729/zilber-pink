import ZilberPink.Hodge
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Zariski closure in the space of frames

Use all complex polynomial relations in the entries, retaining
invertible matrices. Functions with a polynomial denominator
nonvanishing on this open set give the same vanishing tests.
-/

namespace ZilberPink.Coordinates

open MvPolynomial

variable {r : ℕ}

/-- Relative affine Zariski closure of a set of frames inside GL. -/
def frameClosure (S : Set (Mat r)) : Set (Mat r) :=
  {B | B.det ≠ 0 ∧ ∀ p : MvPolynomial (Fin r × Fin r) ℂ,
    (∀ C ∈ S, eval (fun ij => C ij.1 ij.2) p = 0) → eval (fun ij => B ij.1 ij.2) p = 0}

/-- A quotient of polynomials whose denominator is nonzero on GL. -/
def FrameRegular (f : Mat r → ℂ) : Prop :=
  ∃ p q : MvPolynomial (Fin r × Fin r) ℂ, ∀ B : Mat r, B.det ≠ 0 →
    eval (fun ij => B ij.1 ij.2) q ≠ 0 ∧
      f B = eval (fun ij => B ij.1 ij.2) p / eval (fun ij => B ij.1 ij.2) q

namespace FrameRegular

variable {f g : Mat r → ℂ} {S : Set (Mat r)} {B : Mat r}

theorem zero_of_mem_closure (hf : FrameRegular f) (hS : ∀ C ∈ S, C.det ≠ 0)
    (hz : ∀ C ∈ S, f C = 0) (hB : B ∈ frameClosure S) : f B = 0 := by
  obtain ⟨p, q, h⟩ := hf
  rw [(h B hB.1).2, hB.2 p, zero_div]
  intro C hC
  obtain ⟨hn, he⟩ := h C (hS C hC)
  rw [hz C hC] at he
  exact (div_eq_zero_iff.mp he.symm).resolve_right hn

theorem const (c : ℂ) : FrameRegular (fun _ : Mat r => c) :=
  ⟨C c, 1, fun _ _ => by simp⟩

theorem entry (i j : Fin r) : FrameRegular (fun B : Mat r => B i j) :=
  ⟨X (i, j), 1, fun _ _ => by simp⟩

theorem inv_entry (i j : Fin r) : FrameRegular (fun B : Mat r => B⁻¹ i j) := by
  let A : Matrix (Fin r) (Fin r) (MvPolynomial (Fin r × Fin r) ℂ) := fun l m => X (l, m)
  refine ⟨A.adjugate i j, A.det, fun T hT => ?_⟩
  let φ := eval (fun ij : Fin r × Fin r => T ij.1 ij.2)
  have hm : φ.mapMatrix A = T := by ext l m; simp [φ, A]
  have hd : φ A.det = T.det := by rw [φ.map_det, hm]
  have ha : φ (A.adjugate i j) = T.adjugate i j := by
    have h := φ.map_adjugate A
    rw [hm] at h
    exact congrArg (fun D : Mat r => D i j) h
  change φ A.det ≠ 0 ∧ T⁻¹ i j = φ (A.adjugate i j) / φ A.det
  rw [hd, ha, Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul,
    div_eq_inv_mul]
  exact ⟨hT, rfl⟩

theorem add (hf : FrameRegular f) (hg : FrameRegular g) :
    FrameRegular (fun B => f B + g B) := by
  obtain ⟨p, q, hp⟩ := hf
  obtain ⟨s, t, hs⟩ := hg
  refine ⟨p * t + q * s, q * t, fun B hB => ?_⟩
  obtain ⟨hq, he⟩ := hp B hB
  obtain ⟨ht, he'⟩ := hs B hB
  simp only [map_mul, map_add, he, he']
  exact ⟨mul_ne_zero hq ht, div_add_div _ _ hq ht⟩

theorem mul (hf : FrameRegular f) (hg : FrameRegular g) :
    FrameRegular (fun B => f B * g B) := by
  obtain ⟨p, q, hp⟩ := hf
  obtain ⟨s, t, hs⟩ := hg
  refine ⟨p * s, q * t, fun B hB => ?_⟩
  obtain ⟨hq, he⟩ := hp B hB
  obtain ⟨ht, he'⟩ := hs B hB
  simp only [map_mul, he, he']
  exact ⟨mul_ne_zero hq ht, div_mul_div_comm _ _ _ _⟩

variable {I : Type*} {u : I → Mat r → ℂ}

theorem sum (s : Finset I) (h : ∀ i, FrameRegular (u i)) :
    FrameRegular (fun B => ∑ i ∈ s, u i B) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using const (r := r) 0
  | insert i s hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih

theorem prod (s : Finset I) (h : ∀ i, FrameRegular (u i)) :
    FrameRegular (fun B => ∏ i ∈ s, u i B) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using const (r := r) 1
  | insert i s hi ih => simpa only [Finset.prod_insert hi] using (h i).mul ih

theorem det [Fintype I] [DecidableEq I] {A : Mat r → Matrix I I ℂ}
    (h : ∀ i j, FrameRegular (fun B => A B i j)) : FrameRegular (fun B => (A B).det) := by
  simp_rw [Matrix.det_apply']
  exact sum Finset.univ fun σ => (const _).mul (prod Finset.univ fun i => h (σ i) i)

end FrameRegular
end ZilberPink.Coordinates
