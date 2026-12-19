import ZilberPink.ArithmeticFrameAugmentation
import Mathlib.LinearAlgebra.Matrix.Permutation

namespace ZilberPink.ArithmeticFrame

open Set Function Filter
open scoped Topology
noncomputable section


open MonoidAlgebra
open scoped Matrix.Norms.L2Operator
variable {G I : Type} [Group G] [Fintype G] [Fintype I] [DecidableEq I]

def permute (R : Type*) [CommRing R] (ρ : G →* Equiv.Perm I) :
    MonoidAlgebra R G →ₐ[R] Matrix I I R :=
  lift R _ _ (Matrix.permMatrixHom.comp ρ)

theorem permute_sum (R : Type*) [CommRing R] (ρ : G →* Equiv.Perm I) (v : MonoidAlgebra R G) :
    permute R ρ v = ∑ g, v.coeff g • (ρ g)⁻¹.permMatrix R := lift_sum _ _

/-- This is the Euclidean operator norm on a permutation register. -/
theorem norm_permute_le (ρ : G →* Equiv.Perm I) (v : MonoidAlgebra ℂ G) :
    ‖permute ℂ ρ v‖ ≤ ∑ g, ‖v.coeff g‖ := by
  rw [permute_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun g _ => ?_)
  rw [norm_smul]
  exact mul_le_of_le_one_right (norm_nonneg _) (Matrix.permMatrix_l2_opNorm_le _)

/-- At a nonarchimedean place the maximum coefficient bound suffices.
Here the nonarchimedean triangle inequality is given explicitly. -/
theorem permute_nonarchimedean {R : Type*} [Field R] (ρ : G →* Equiv.Perm I)
    (h : AbsoluteValue R ℝ) (hh : ∀ x y, h (x+y) ≤ max (h x) (h y))
    (v : MonoidAlgebra R G) {B : ℝ} (hB : ∀ g, h (v.coeff g) ≤ B) (i j : I) :
    h (permute R ρ v i j) ≤ B := by
  classical
  have hb : 0 ≤ B := (h.nonneg _).trans (hB 1)
  have hs (s : Finset G) : h (∑ g ∈ s, v.coeff g * (ρ g)⁻¹.permMatrix R i j) ≤ B := by
    induction s using Finset.induction_on with
    | empty => simpa using hb
    | insert g s hg ih =>
      rw [Finset.sum_insert hg]
      refine (hh _ _).trans (max_le ?_ ih)
      change h (_ * if _ then 1 else 0) ≤ B
      split
      · simpa using hB g
      · simpa using hb
  simpa only [permute_sum,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul] using hs Finset.univ

end
end ZilberPink.ArithmeticFrame
