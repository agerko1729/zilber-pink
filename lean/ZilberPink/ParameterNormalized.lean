import ZilberPink.ParameterEquation
import ZilberPink.ProjectiveHeight
import ZilberPink.HeightEmbedding

/-!
# Normalizing a plane equation by its leading scalar
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

open Polynomial
namespace Equation

abbrev Poly := Polynomial (Polynomial ℂ)
abbrev Box (d : ℕ) := Fin (d+1) × Fin (d+1)

/-- A common scalar need not be algebraic. The bound is on
the projective field height of the coefficient array. -/
def Projective (d : ℕ) (H : ℝ) (p : Poly) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : NumberField K) (σ : K →+* ℂ) (v : Box d → K) (a : ℂ),
    a ≠ 0 ∧ Height.logHeight v ≤ H ∧ ∀ ij : Box d, (p.coeff ij.1).coeff ij.2 = a * σ (v ij)

variable {d : ℕ} {H : ℝ} {p : Poly}

theorem Projective.ratio (h : Projective d H p) (i j : Box d) :
    ‖(p.coeff i.1).coeff i.2 / (p.coeff j.1).coeff j.2‖ ≤ Real.exp H := by
  obtain ⟨K,hK,hF,σ,v,a,ha,hh,he⟩ := h
  letI := hK
  letI := hF
  rw [he,he,mul_div_mul_left _ _ ha,← map_div₀]
  have ht := (ProjectiveHeight.logHeight₁_div_le v i j).trans hh
  rw [Height.logHeight₁_eq_log_mulHeight₁] at ht
  exact (HeightBox.norm_embedding_le_mulHeight₁ σ _).trans ((Real.log_le_iff_le_exp (Height.mulHeight₁_pos _)).mp ht)

def normalized (p : Poly) : Poly := C (C p.leadingCoeff.leadingCoeff⁻¹) * p

theorem coeff_normalized (i j : ℕ) :
    ((normalized p).coeff i).coeff j = (p.coeff i).coeff j / p.leadingCoeff.leadingCoeff := by
  rw [normalized,coeff_C_mul,coeff_C_mul,div_eq_mul_inv,mul_comm]

theorem normalized_degree (hp : p ≠ 0) : (normalized p).natDegree = p.natDegree := by
  unfold normalized
  apply natDegree_C_mul
  simp [hp]

theorem normalized_leading (hp : p ≠ 0) :
    (normalized p).leadingCoeff = C p.leadingCoeff.leadingCoeff⁻¹ * p.leadingCoeff := by
  rw [← coeff_natDegree,normalized_degree hp,normalized,coeff_C_mul,coeff_natDegree]

theorem normalized_scalar (hp : p ≠ 0) : (normalized p).leadingCoeff.leadingCoeff = 1 := by
  have hn : p.leadingCoeff.leadingCoeff ≠ 0 := by simp [hp]
  rw [normalized_leading hp,leadingCoeff_mul,leadingCoeff_C,inv_mul_cancel₀ hn]

theorem normalized_roots (hp : p ≠ 0) : (normalized p).leadingCoeff.roots = p.leadingCoeff.roots := by
  rw [normalized_leading hp,roots_C_mul _ (by simp [hp])]

theorem normalized_eval {z y : ℂ} (he : eval₂ (evalRingHom z) y p = 0) :
    eval₂ (evalRingHom z) y (normalized p) = 0 := by
  rw [normalized,eval₂_mul,he,mul_zero]

end Equation

end
end ZilberPink.Energy.Characters
