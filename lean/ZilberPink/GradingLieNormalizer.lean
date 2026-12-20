import ZilberPink.LieNormalizer
import ZilberPink.LieIdeal
import ZilberPink.RationalLieCore
import ZilberPink.NormalizingDirections

/-!
# Rational Lie spaces containing the grading see every flag direction
-/

namespace ZilberPink.Coordinates.GradingLie

open Function Set Filter
open scoped Topology
noncomputable section

open Module
variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {B : Mat r} {R : Submodule ℂ (Mat r)}

def Closed (R : Submodule ℂ (Mat r)) : Prop :=
  ∀ X ∈ R, ∀ Y ∈ R, X*Y-Y*X ∈ R

theorem closed_lie {G : Set (Mat r)} (hg : RationalGroup G) : Closed (lieSpace hg) :=
  fun _ hx _ hy => hg.commutator_mem_lie hx hy

theorem rational_lie {G : Set (Mat r)} (hg : RationalGroup G) : RationalSpace (lieSpace hg) :=
  fun σ _ hx => hg.map_mem_lie σ hx

theorem point_normalizes (hB : B.det ≠ 0) (hR : RationalSpace R) (hc : Closed R)
    (hg : grade w a B ∈ R) : pointGroup w a B ⊆ normalizer R := by
  let G := rational_normalizer hR
  have hd : grade w a B ∈ lie (normalizer R) := lie_normalizer_iff.mpr (hc _ hg)
  have hv : (fun i j => deriv (fun t => torusFlow w a B Complex.I t i j) 0) ∈ lie (normalizer R) := by
    rw [torusFlow_deriv_I]
    exact smul_mem_lie Complex.I hd
  apply pointGroup_le _ _ _ G
  rw [hodgeTorus_eq_range w a B hB]
  rintro _ ⟨⟨z,hz⟩,rfl⟩
  have hi := G.mem_of_flow (torusFlow_zero w a B hB Complex.I)
    (torusFlow_add w a B hB Complex.I)
    (fun i j => (torusFlow_analyticAt w a B Complex.I 0 i j).differentiableAt) hv z.arg
  let T := torusOperator w a B ‖z‖
  have hm : T ∈ normalizer R := by
    have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
    have ht := torus_le_pointGroup w a B (torusOperator_mem w a B hB
      (show (‖z‖ : ℂ) ≠ 0 by exact_mod_cast hn))
    have hu : T.det ≠ 0 := (rational_pointGroup w a B hB).det_ne ht
    refine ⟨hu,fun X hx => ?_⟩
    have he : T*X = X*T := by
      unfold T
      rw [torusOperator_real w a B hB _ hn,smul_mul_assoc,mul_smul_comm,one_mul,mul_one]
    rwa [he,mul_assoc,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hu),mul_one]
  have he := G.mul_mem _ hm _ hi
  change torusOperator w a B z ∈ normalizer R
  simpa only [T,torusFlow,←torusOperator_mul w a B hB,Complex.norm_mul_exp_arg_mul_I] using he

theorem normalizes (hB : B.det ≠ 0) (hR : RationalSpace R) (hc : Closed R) (hg : grade w a B ∈ R) :
    ∀ X ∈ lieSpace (rational_pointGroup w a B hB), ∀ Y ∈ R, X*Y-Y*X ∈ R := by
  intro X hx
  exact lie_normalizer_iff.mp (lieSpace_mono _ (rational_normalizer hR) (point_normalizes hB hR hc hg) hx)

theorem rank_le (hB : B.det ≠ 0) (hR : RationalSpace R) (hc : Closed R) (hg : grade w a B ∈ R) :
    Filtered.rank (parabolicSpace a B) (lieSpace (rational_pointGroup w a B hB)) ≤
      Filtered.rank (parabolicSpace a B) R :=
  GradeProjection.rank_le_of_normalizes hB hg hc (normalizes hB hR hc hg)

end
end ZilberPink.Coordinates.GradingLie
