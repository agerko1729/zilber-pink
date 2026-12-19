import ZilberPink.TannakianCoefficients
import ZilberPink.TRRelativeHom

/-!
# Regular functions on the algebraic image pull back to the coefficient algebra
-/

namespace ZilberPink.Tannakian

open Coordinates MatrixWords Arithmetic
noncomputable section

variable {G : Type} [Group G] {r s : ℕ} (ρ : G →* Mat r)

theorem eval_mem (b : Bool) (p : Pol r) :
    (fun g => eval (ρ (if b then g else g⁻¹)) p) ∈ coefficients ρ := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    simp only [eval,MvPolynomial.eval_C]
    exact (coefficients ρ).algebraMap_mem c
  | add p q hp hq =>
    simp only [map_add]
    exact (coefficients ρ).add_mem hp hq
  | mul_X p i hp =>
    simp only [map_mul]
    have hx : (fun g => eval (ρ (if b then g else g⁻¹)) (MvPolynomial.X i)) ∈ coefficients ρ := by
      simp only [eval,MvPolynomial.eval_X]
      exact entry_mem ρ (b,i)
    exact (coefficients ρ).mul_mem hp hx

theorem regular_mem {D : Set (Mat r)} (hd : ∀ A ∈ affine D, A.det ≠ 0 → A ∈ D)
    (hρ : ∀ g, ρ g ∈ D) {f : Mat r → ℂ} (hf : GroupRegular D f) :
    (fun g => f (ρ g)) ∈ coefficients ρ := by
  obtain ⟨p,q,m,hq,hp⟩ := hf.exists_det_formula hd
  have he : (fun g => f (ρ g)) = fun g => eval (ρ g) p * eval (ρ g⁻¹) q := by
    funext g
    rw [← hp _ (hρ g),hq,hq,mul_assoc,← mul_pow,← Matrix.det_mul,← map_mul,mul_inv_cancel,
      map_one,Matrix.det_one,one_pow,mul_one]
  rw [he]
  exact (coefficients ρ).mul_mem (eval_mem ρ true p) (eval_mem ρ false q)

/-- No rationality or multiplicativity hypothesis on the factor is needed. -/
theorem character_mem_of_regular (τ : G →* Mat s) {D : Set (Mat r)}
    (hd : ∀ A ∈ affine D, A.det ≠ 0 → A ∈ D) (hρ : ∀ g, ρ g ∈ D)
    {F : Mat r → Mat s} (hF : ∀ i j, GroupRegular D (fun A => F A i j))
    (he : ∀ g, τ g = F (ρ g)) : matrixTrace τ ∈ coefficients ρ := by
  apply trace_mem (coefficients ρ).toSubmodule τ
  intro i j
  simp only [he]
  exact regular_mem ρ hd hρ (hF i j)

end
end ZilberPink.Tannakian
