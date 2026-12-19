import ZilberPink.TowerGrowthNorm

/-!
# The coordinate matrix for the weighted norm at a crossing
-/

namespace ZilberPink.Coordinates.JointCusp.StepFrame

open Function Set Filter
open scoped Topology
noncomputable section

open Matrix SplitAnalytic
variable {r : ℕ} {w : ℤ} (a : Fin r → ℤ) (τ : Equiv.Perm (Fin r)) (p : ℤ) (L : Mat r)

open Module Tower
variable (b : Basis (Fin r) ℂ (Vec r)) (s : Fin r → ℝ)

def basisMatrix := LinearMap.toMatrix' b.equivFun.toLinearMap

def change : Mat r := diagonal (fun i => (Real.sqrt (s i) : ℂ)) * basisMatrix b

def size (v : Vec r) : ℝ := ∑ i, ‖v i‖^2

theorem basis_apply (v : Vec r) (i : Fin r) :
    (basisMatrix b).mulVec v i = b.coord i v := by
  rw [basisMatrix,LinearMap.toMatrix'_mulVec]
  rfl

theorem change_apply (v : Vec r) (i : Fin r) :
    (change b s).mulVec v i = Real.sqrt (s i) * b.coord i v := by
  rw [change,← mulVec_mulVec,mulVec_diagonal,basis_apply]

theorem change_det (hs : ∀ i, 0 < s i) : (change b s).det ≠ 0 := by
  intro hh
  obtain ⟨v,hv,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hh
  apply hv
  apply b.equivFun.injective
  rw [map_zero]
  funext i
  have ht := congrFun he i
  rw [change_apply,Pi.zero_apply] at ht
  exact (mul_eq_zero.mp ht).resolve_left (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hs i)).ne')

theorem size_change {k : ℕ} {T : List (Index k)} {y : Index k → ℝ} (m : Fin r → Index k → ℤ)
    (hy : admissible y 1 T) (v : Vec r) :
    size ((change b (fun i => factor y (m i) T)).mulVec v) = normSq b m y T v := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [change_apply,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    Real.sq_sqrt (factor_pos _ hy zero_lt_one).le]
end
end ZilberPink.Coordinates.JointCusp.StepFrame
