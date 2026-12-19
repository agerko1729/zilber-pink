import ZilberPink.YASetup
import ZilberPink.YAConjugate

/-!
# The normalized action by substitution and change of basis

The action is defined on every normalized continuous system. It fixes
the generator entries and row modulo four, and acts on each coefficient
by inverse substitution.
-/

namespace ZilberPink.Trace.Markings
open Matrix
noncomputable section

variable {W F H D T Γ : Type*} [Group W] [Group F] [TopologicalSpace F] [Group Γ]
  [Fintype D] [DecidableEq D] [Fintype T] (M : Markings W F H D T Γ)

def act (g : M.kernel) (x : M.State) : M.State where
  full := rebase x.full (M.subst g) (M.change g x)
  continuous := (continuous_const.mul (x.continuous.comp (M.continuous_α _))).mul continuous_const
  normalized := normalized_rebase _ _ _ (M.fixes g x)
    (fun i j => congrArg (fun B => B i j) (M.change_val g x))

theorem state_ext {x y : M.State} (h : x.full = y.full) : x = y := by
  cases x
  cases y
  cases h
  rfl

theorem change_one (x : M.State) : M.change 1 x = 1 := by
  apply Units.ext
  rw [M.change_val, basis, M.subst_one, x.normalized.basisMatrix_id]
  rfl

theorem change_mul (g k : M.kernel) (x : M.State) :
    M.change (g*k) x = M.change k x * M.change g (M.act k x) := by
  apply Units.ext
  rw [Units.val_mul, M.change_val (g*k) x, M.change_val g (M.act k x)]
  change basisMatrix M.e (M.ι ∘ M.w) M.b x.full (M.subst (g*k)) =
    (M.change k x : Matrix D D ℤ_[2]) * basisMatrix M.e (M.ι ∘ M.w) M.b
      (rebase x.full (M.subst k) (M.change k x)) (M.subst g)
  rw [M.subst_mul, basisMatrix_rebase _ _ _ _ (M.fixes k x), ← mul_assoc, Units.mul_inv, one_mul]

instance : MulAction M.kernel M.State where
  smul := M.act
  one_smul x := by
    apply M.state_ext
    change rebase x.full (M.subst 1) (M.change 1 x) = x.full
    rw [M.change_one, M.subst_one, rebase_id]
  mul_smul g k x := by
    apply M.state_ext
    change rebase x.full (M.subst (g*k)) (M.change (g*k) x) =
      rebase (rebase x.full (M.subst k) (M.change k x)) (M.subst g) (M.change g (M.act k x))
    rw [M.change_mul, M.subst_mul, rebase_comp]

theorem coefficient_smul (g : M.kernel) (x : M.State) (a : F) :
    coefficient (g • x).full M.e a = coefficient x.full M.e (M.α (g : Γ)⁻¹ a) :=
  coefficient_rebase _ _ _ (M.fixes g x) a

theorem agree_four (g : M.kernel) (x : M.State) :
    Agree (red 2) M.u (M.ordinary (g • x)) (M.ordinary x) := by
  have hc := M.change_mod_four g x
  constructor
  · intro j
    change red 2 ((x.full.row ᵥ* (M.change g x : Matrix D D ℤ_[2])) j) = _
    rw [RingHom.map_vecMul, ← RingHom.mapMatrix_apply, hc, vecMul_one]
    rfl
  · intro i
    change (red 2).mapMatrix
      ((↑(M.change g x)⁻¹ : Matrix D D ℤ_[2]) * x.full.P (M.subst g (M.ι (M.u i))) *
        (M.change g x : Matrix D D ℤ_[2])) = _
    rw [map_mul, map_mul, hc, red_unit_inv_eq_one hc, one_mul, mul_one]
    exact fixed_mod_four g.property x.full.P x.continuous _

end
end ZilberPink.Trace.Markings
