import ZilberPink.YABlock
import ZilberPink.YABasis

/-!
# The normalized continuous pointed systems of a word group
-/

namespace ZilberPink.Trace
open Matrix
noncomputable section

/-- `W` is the group of ordinary words, dense in `F`. The additional
basis condition is that the distinguished basis expression is supported
on the identity word. -/
structure Markings (W F H D T Γ : Type*) [Group W] [Group F] [TopologicalSpace F] [Group Γ] where
  ι : W →* F
  dense : DenseRange ι
  u : H → W
  generates : Subgroup.closure (Set.range u) = ⊤
  α : Γ →* MulAut F
  continuous_α : ∀ g, Continuous (α g)
  e : D
  w : T → W
  b : D → T → ℤ_[2]
  first : ∀ a, b e a ≠ 0 → w a = 1

namespace Markings
variable {W F H D T Γ : Type*} [Group W] [Group F] [TopologicalSpace F] [Group Γ]
  [Fintype D] [DecidableEq D] (M : Markings W F H D T Γ)

abbrev kernel : Subgroup Γ := substitutionKernel M.α M.continuous_α (FourBlocks D)

instance [Finite H] : M.kernel.FiniteIndex :=
  finiteIndex_substitutionKernel M.α M.continuous_α M.ι M.dense M.u M.generates

theorem isOpen_kernel [Finite H] [TopologicalSpace Γ]
    (h : ∀ i, Continuous (fun g => M.α g⁻¹ (M.ι (M.u i)))) :
    IsOpen (M.kernel : Set Γ) :=
  isOpen_substitutionKernel M.α M.continuous_α M.ι M.dense M.u M.generates h

def subst (g : M.kernel) : F →* F := (M.α (g : Γ)⁻¹).toMonoidHom

theorem subst_one : M.subst 1 = MonoidHom.id F := by
  ext x
  change M.α (1 : Γ)⁻¹ x = x
  rw [inv_one, map_one]
  rfl

theorem subst_mul (g k : M.kernel) : M.subst (g*k) = (M.subst k).comp (M.subst g) := by
  ext x
  change M.α ((g : Γ)*(k : Γ))⁻¹ x = M.α (k : Γ)⁻¹ (M.α (g : Γ)⁻¹ x)
  rw [_root_.mul_inv_rev, map_mul]
  rfl

variable [Fintype T]

structure State where
  full : Pointed F D ℤ_[2]
  continuous : Continuous full.P
  normalized : Normalized full M.e (M.ι ∘ M.w) M.b

def ordinary (x : M.State) : Pointed W D ℤ_[2] := ⟨x.full.P.comp M.ι, x.full.row⟩

theorem ordinary_normalized (x : M.State) : Normalized (M.ordinary x) M.e M.w M.b := x.normalized

theorem red_of_agree {x y : M.State} {n : ℕ}
    (h : Agree (red n) M.u (M.ordinary x) (M.ordinary y)) (a : F) :
    (red n).mapMatrix (x.full.P a) = (red n).mapMatrix (y.full.P a) := by
  let R (z : M.State) : ContinuousReps F (Matrix D D (ZMod (2^n))) :=
    ⟨(red n).mapMatrix.toMonoidHom.comp z.full.P, z.continuous.matrix_map (continuous_red n)⟩
  have he : R x = R y := reps_ext M.ι M.dense M.u M.generates h.2
  exact congrArg (fun ρ => ρ.val a) he

def basis (g : M.kernel) (x : M.State) :=
  basisMatrix M.e (M.ι ∘ M.w) M.b x.full (M.subst g)

theorem basis_mod_four (g : M.kernel) (x : M.State) : (red 2).mapMatrix (M.basis g x) = 1 := by
  have he : (red 2).mapMatrix (M.basis g x) =
      (red 2).mapMatrix (basisMatrix M.e (M.ι ∘ M.w) M.b x.full (MonoidHom.id F)) := by
    ext i j
    rw [basis, basisMatrix_map, basisMatrix_map]
    apply Finset.sum_congr rfl
    intro a _
    have ht := fixed_mod_four g.property x.full.P x.continuous (M.ι (M.w a))
    exact congrArg (fun B => red 2 (M.b j a) * B i M.e) ht
  rw [he, x.normalized.basisMatrix_id, map_one]

def change (g : M.kernel) (x : M.State) : (Matrix D D ℤ_[2])ˣ :=
  (unit_of_red_identity (M.basis_mod_four g x)).unit

theorem change_val (g : M.kernel) (x : M.State) : (M.change g x : Matrix D D ℤ_[2]) = M.basis g x :=
  IsUnit.unit_spec _

theorem change_mod_four (g : M.kernel) (x : M.State) :
    (red 2).mapMatrix (M.change g x : Matrix D D ℤ_[2]) = 1 := by
  rw [M.change_val, M.basis_mod_four]

theorem fixes (g : M.kernel) (x : M.State) : FixesColumn M.e (M.change g x : Matrix D D ℤ_[2]) := by
  rw [M.change_val]
  exact x.normalized.fixesColumn (fun a h => by simp [M.first a h]) _

end Markings
end
end ZilberPink.Trace
