import ZilberPink.YAExtension

/-!
# Kernel of the geometric representation of a reduced pointed system
-/

namespace ZilberPink.Trace.Markings

open Function Set Filter
open scoped Topology
noncomputable section

variable {W F H D T Γ : Type} [Group W] [Group F] [TopologicalSpace F] [Group Γ]
    [Fintype D] [DecidableEq D] [Fintype T] (M : Markings W F H D T Γ) (x : M.State) (m : ℕ)

abbrev finiteMatrices := (M.level m x).P.toHomUnits

theorem continuous_finiteMatrices [IsTopologicalGroup F] : Continuous (M.finiteMatrices x m) :=
  Units.continuous_iff.mpr ⟨M.continuous_level x m,(M.continuous_level x m).comp continuous_inv⟩

theorem level_kernel (g : M.kernel) (hg : M.level m (g • x) = M.level m x) (a : F) :
    M.finiteMatrices x m (M.α g.val a) = 1 ↔ M.finiteMatrices x m a = 1 := by
  let Q := M.finiteMatrices x m
  let C := reduceUnit (red m) (M.change g x)
  have he : Q (M.α g.val a) = C⁻¹ * Q a * C := by
    rw [M.level_smul] at hg
    have hp := congrArg (fun y => y.P (M.α g.val a)) hg.symm
    have ha : M.subst g (M.α g.val a) = a := by
      change (M.α g.val⁻¹ * M.α g.val) a = a
      rw [← map_mul,inv_mul_cancel,map_one]
      rfl
    apply Units.ext
    change (M.level m x).P _ = (C⁻¹).val * (M.level m x).P (M.subst g (M.α g.val a)) * C.val at hp
    rwa [ha] at hp
  change Q _ = 1 ↔ Q _ = 1
  rw [he]
  constructor
  · intro h
    have h' := congrArg (fun z => C * z * C⁻¹) h
    simpa only [mul_assoc,mul_inv_cancel_left,mul_inv_cancel,mul_one,one_mul] using h'
  intro h
  rw [h,mul_one,inv_mul_cancel]

end
end ZilberPink.Trace.Markings
