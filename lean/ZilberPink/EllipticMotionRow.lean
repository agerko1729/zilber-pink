import ZilberPink.ProjectiveBranchesAgreement
import ZilberPink.EllipticMotionRatio

/-!
# A nonconstant projective row recovers the return matrix up to one scalar
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

open Infinitesimal Matrix PathCover DiskFlow LogDegree OrbitDescent.Jet PlaneVariation FilteredLine.LineJet
namespace EllipticMotion
variable {x u : ℂ} {P : Finset ℂ} {σ : ArithmeticAut}

open ProjectiveBranches

def vector (b : ℂ → ℂ) : Row := fun t => ![-b t,1]

def turn (f : Row) (M : Mat 2) : Row := fun t => vecMul (f t) M

theorem turn_mul (f : Row) (M N : Mat 2) : turn (turn f M) N = turn f (M*N) :=
  funext fun _ => vecMul_vecMul _ _ _

theorem scalar_of_turn {b : ℂ → ℂ} (hc : ContinuousAt b u) (h₀ : b u = 0)
    (hn : ∃ᶠ t in 𝓝 u, b t ≠ 0) {M N : Mat 2} (hm : M.det ≠ 0)
    (h : Agrees u (turn (vector b) M) (turn (vector b) N)) :
    ∃ c : ℂ, N = c • M := by
  let W := N * M⁻¹
  have he : W*M = N := by unfold W;rw [mul_assoc,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hm),mul_one]
  have hv : Agrees u (turn (turn (vector b) M) M⁻¹) (turn (turn (vector b) N) M⁻¹) := h.mul_right _
  rw [turn_mul,turn_mul,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hm)] at hv
  have hs : W = W 0 0 • (1 : Mat 2) := by
    apply scalar_of_ratio hc h₀ hn
    filter_upwards [hv] with t ht
    change vecMul (vector b t) 1 0 * vecMul (vector b t) W 1 =
      vecMul (vector b t) 1 1 * vecMul (vector b t) W 0 at ht
    rw [vecMul_one] at ht
    simp [vecMul,dotProduct,Fin.sum_univ_two,vector] at ht
    linear_combination ht
  exact ⟨W 0 0,he.symm.trans (by conv_lhs => rw [hs,smul_mul_assoc,one_mul])⟩
end EllipticMotion
end
end ZilberPink.Fuchsian
