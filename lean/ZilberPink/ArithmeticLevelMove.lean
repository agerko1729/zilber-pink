import ZilberPink.ArithmeticLevelKernel

/-!
# How a change of packet transforms the reduced geometric kernel
-/

namespace ZilberPink.Trace.Markings

open Function Set Filter
open scoped Topology
noncomputable section

variable {W F H D T Γ : Type} [Group W] [Group F] [TopologicalSpace F] [Group Γ]
    [Fintype D] [DecidableEq D] [Fintype T] (M : Markings W F H D T Γ) (x : M.State) (m : ℕ)

theorem moved_matrices (g : M.kernel) (a : F) :
    M.finiteMatrices (g • x) m a = (reduceUnit (red m) (M.change g x))⁻¹ *
      M.finiteMatrices x m ((M.α g.val).symm a) * reduceUnit (red m) (M.change g x) := by
  apply Units.ext
  change (M.level m (g • x)).P a = _
  rw [M.level_smul]
  have he : M.subst g a = (M.α g.val).symm a := by
    change M.α g.val⁻¹ a = _
    rw [map_inv]
    rfl
  change _ * (M.level m x).P (M.subst g a) * _ = _
  rw [he]
  rfl

theorem moved_kernel (g : M.kernel) (a : F) :
    M.finiteMatrices (g • x) m a = 1 ↔ M.finiteMatrices x m ((M.α g.val).symm a) = 1 := by
  rw [M.moved_matrices]
  let C := reduceUnit (red m) (M.change g x)
  change C⁻¹ * _ * C = 1 ↔ _
  rw [← eq_mul_inv_iff_mul_eq,one_mul,inv_mul_eq_iff_eq_mul,mul_inv_cancel]

end
end ZilberPink.Trace.Markings
