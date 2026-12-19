import ZilberPink.ODCriterion

/-!
# Composition of projective changes of basis
-/

namespace ZilberPink.OrbitDescent

variable {ι α β : Type} [Fintype ι] [Fintype α] [DecidableEq α]
    {x y z : Copies ι α β} {A B : Matrix ι ι ℂ}

theorem conjugate_act (σ : ArithmeticAut) (A : Matrix ι ι ℂ) (x : Copies ι α β) :
    conjugate σ (act A x) = act (A.map σ) (conjugate σ x) := by
  ext i j
  change σ ((power α A).mulVec (x i) j) = (power α (A.map σ)).mulVec (σ ∘ x i) j
  simp only [Matrix.mulVec, dotProduct, power, Function.comp_apply, map_sum, map_mul, map_prod, Matrix.map_apply]

theorem LineMoves.trans (h : LineMoves x y A) (h' : LineMoves y z B) : LineMoves x z (B * A) := by
  obtain ⟨s, hs, he⟩ := h
  obtain ⟨t, ht, hf⟩ := h'
  exact ⟨s * t, mul_ne_zero hs ht, by rw [act_mul, he, map_smul, hf, smul_smul]⟩

theorem lineMoves_act (A : Matrix ι ι ℂ) (x : Copies ι α β) : LineMoves x (act A x) A :=
  ⟨1, one_ne_zero, (one_smul _ _).symm⟩

theorem LineMoves.map (h : LineMoves x y A) (σ : ArithmeticAut) :
    LineMoves (conjugate σ x) (conjugate σ y) (A.map σ) := by
  obtain ⟨t, ht, he⟩ := h
  refine ⟨σ t, (map_ne_zero σ).mpr ht, ?_⟩
  rw [← conjugate_act, he]
  exact funext fun j => funext fun i => σ.map_mul t (y j i)

variable [DecidableEq ι]

theorem map_det_ne_zero (σ : ArithmeticAut) (ha : A.det ≠ 0) : (A.map σ).det ≠ 0 := by
  change (σ.toRingEquiv.mapMatrix A).det ≠ 0
  rw [← σ.toRingEquiv.map_det]
  exact (map_ne_zero σ).mpr ha

theorem LineMoves.symm (h : LineMoves x y A) (ha : A.det ≠ 0) : LineMoves y x A⁻¹ := by
  obtain ⟨t, ht, he⟩ := h
  have hh := congrArg (act A⁻¹) he
  rw [← act_mul, A.nonsing_inv_mul (isUnit_iff_ne_zero.mpr ha), act_one, map_smul] at hh
  exact ⟨t⁻¹, inv_ne_zero ht, by rw [hh, inv_smul_smul₀ ht]⟩

theorem lineMoves_one (x : Copies ι α β) : LineMoves x x (1 : Matrix ι ι ℂ) :=
  ⟨1, one_ne_zero, by rw [act_one, one_smul]⟩

end ZilberPink.OrbitDescent
