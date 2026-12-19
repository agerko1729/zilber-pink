import ZilberPink.OWAlgebraic
import ZilberPink.ODPower

/-!
# The alternating maps as sums of permutations

Each wedge test is the image of one copy of a tensor power
under an explicitly signed sum of slot permutations. Two
such maps use the same tensor power and are equivariant for
the common action on its slots.
-/

namespace ZilberPink.OrbitDescent

noncomputable section

variable {α β ι : Type} {l : ℕ}

def blockPerm (p : Fin l → β × Equiv.Perm α) (s : Equiv.Perm (Fin l)) :
    Equiv.Perm (Slots l α) where
  toFun i := ⟨s i.1, (p i.1).2 i.2⟩
  invFun i := ⟨s.symm i.1, (p (s.symm i.1)).2.symm i.2⟩
  left_inv := by rintro ⟨i,j⟩; simp
  right_inv := by rintro ⟨i,j⟩; simp

def selectPerm (p : β × Equiv.Perm α) : Copies ι α β →ₗ[ℂ] ((α → ι) → ℂ) where
  toFun x := permuted x p
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def alternate (p : Fin l → β × Equiv.Perm α) :
    Copies ι (Slots l α) (Fin l → β) →ₗ[ℂ] ((Slots l α → ι) → ℂ) :=
  ∑ s : Equiv.Perm (Fin l), ((Equiv.Perm.sign s : ℤ) : ℂ) •
    selectPerm ((fun k => (p k).1), blockPerm p s)

theorem alternate_repeated (x : Copies ι α β) (p : Fin l → β × Equiv.Perm α)
    (t : Slots l α → ι) :
    alternate p (repeated l x) t = wedge (permuted x) p (fun i k => t ⟨i,k⟩) := by
  simp only [alternate, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, wedge, Matrix.det_apply']
  rfl

theorem algebraicRatios_iff_alternate (x : Copies ι α β) :
    AlgebraicRatios x ↔ ∀ (l : ℕ) (p q : Fin l → β × Equiv.Perm α) (a : ℂ),
      alternate p (repeated l x) ≠ 0 →
        alternate q (repeated l x) = a • alternate p (repeated l x) → IsAlgebraic ℚ a := by
  have hn (l : ℕ) (p : Fin l → β × Equiv.Perm α) :
      alternate p (repeated l x) = 0 ↔ wedge (permuted x) p = 0 := by
    constructor
    · intro h
      funext t
      simpa only [alternate_repeated, Pi.zero_apply] using congrFun h (fun i => t i.1 i.2)
    · intro h
      funext t
      simp only [alternate_repeated, h, Pi.zero_apply]
  have he (l : ℕ) (p q : Fin l → β × Equiv.Perm α) (a : ℂ) :
      alternate q (repeated l x) = a • alternate p (repeated l x) ↔
        wedge (permuted x) q = a • wedge (permuted x) p := by
    constructor
    · intro h
      funext t
      simpa only [Pi.smul_apply, alternate_repeated] using congrFun h (fun i => t i.1 i.2)
    · intro h
      funext t
      simp only [Pi.smul_apply, alternate_repeated, h]
  simp only [AlgebraicRatios, ne_eq, hn, he]

variable [Fintype ι] [Fintype α] [DecidableEq α]

theorem perm_power_mulVec (s : Equiv.Perm α) (A : Matrix ι ι ℂ) (y : (α → ι) → ℂ) :
    perm s ((power α A).mulVec y) = (power α A).mulVec (perm s y) := by
  have hr : relabel s.symm (power α A) = power α A := relabel_tensor s.symm (fun _ => A)
  have he := relabel_mulVec s.symm (power α A) (perm s y)
  rw [Equiv.symm_symm, perm_inv, hr] at he
  exact he.symm

theorem selectPerm_act (p : β × Equiv.Perm α) (A : Matrix ι ι ℂ) (x : Copies ι α β) :
    selectPerm p (act A x) = (power α A).mulVec (selectPerm p x) :=
  perm_power_mulVec p.2 A (x p.1)

theorem alternate_act (p : Fin l → β × Equiv.Perm α) (A : Matrix ι ι ℂ)
    (x : Copies ι (Slots l α) (Fin l → β)) :
    alternate p (act A x) = (power (Slots l α) A).mulVec (alternate p x) := by
  simp only [alternate, LinearMap.sum_apply, LinearMap.smul_apply, selectPerm_act,
    Matrix.mulVec_sum, Matrix.mulVec_smul]

end

end ZilberPink.OrbitDescent
