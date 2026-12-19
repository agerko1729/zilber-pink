import ZilberPink.OPPlucker
import ZilberPink.PluckerAction
import ZilberPink.ArithmeticAutomorphism

/-!
# Algebraic generators from projective Plücker coordinates

Normalize a nonzero minor to the identity. The entries of
the resulting basis are ratios of minors, which removes any
common projective scalar.
-/

namespace ZilberPink.OrbitDescent

variable {I : Type} {k : ℕ}

def AlgebraicColumns (k : ℕ) (W : Submodule ℂ (I → ℂ)) : Prop :=
  ∃ C : Matrix I (Fin k) ℂ, LinearIndependent ℂ C.col ∧
    (∀ i j, IsAlgebraic ℚ (C i j)) ∧ C.mulVecLin.range = W

private lemma minors_algebraic {C : Matrix I (Fin k) ℂ}
    (hc : ∀ i j, IsAlgebraic ℚ (C i j)) (t : Fin k → I) : IsAlgebraic ℚ (Plucker.minors C t) := by
  let K := algebraicClosure ℚ ℂ
  have h (i : I) (j : Fin k) : ∃ a : K, algebraMap K ℂ a = C i j :=
    ⟨⟨C i j, mem_algebraicClosure_iff.mpr (hc i j)⟩, rfl⟩
  obtain ⟨a, ha⟩ := Plucker.minors_lift (algebraMap K ℂ) h t
  rw [← ha]
  exact mem_algebraicClosure_iff.mp a.property

theorem algebraicColumns_iff_minors [Fintype I] {B : Matrix I (Fin k) ℂ}
    (hB : LinearIndependent ℂ B.col) :
    AlgebraicColumns k B.mulVecLin.range ↔
      ∃ a : ℂ, a ≠ 0 ∧ ∀ t, IsAlgebraic ℚ (a * Plucker.minors B t) := by
  constructor
  · rintro ⟨C, hC, hc, he⟩
    rw [Matrix.range_mulVecLin, Matrix.range_mulVecLin] at he
    obtain ⟨a, ha, he⟩ := (Plucker.span_eq_iff hB hC).mp he.symm
    refine ⟨a, ha, fun t => ?_⟩
    have := minors_algebraic hc t
    rwa [he, Pi.smul_apply, smul_eq_mul] at this
  rintro ⟨a, ha, he⟩
  have hb := Plucker.minors_ne_zero hB
  obtain ⟨t, ht⟩ : ∃ t, Plucker.minors B t ≠ 0 := by
    by_contra! h
    exact hb (funext h)
  let D := B.submatrix t id
  let C := B * D⁻¹
  have hd : D⁻¹.det ≠ 0 := (D.isUnit_nonsing_inv_det (isUnit_iff_ne_zero.mpr ht)).ne_zero
  have hh : Plucker.minors C = D⁻¹.det • Plucker.minors B := Plucker.minors_mul_right B _
  have hi : LinearIndependent ℂ C.col := by
    apply (wedge_ne_zero_iff C.col id).mp
    change Plucker.minors C ≠ 0
    rw [hh]
    exact smul_ne_zero hd hb
  refine ⟨C, hi, ?_, ?_⟩
  · intro i j
    change IsAlgebraic ℚ ((B * (B.submatrix t id)⁻¹) i j)
    rw [Plucker.normalized_entry, ← mul_div_mul_left _ _ ha]
    exact mem_algebraicClosure_iff.mp ((algebraicClosure ℚ ℂ).div_mem
      (mem_algebraicClosure_iff.mpr (he _)) (mem_algebraicClosure_iff.mpr (he _)))
  · rw [Matrix.range_mulVecLin, Matrix.range_mulVecLin]
    exact ((Plucker.span_eq_iff hB hi).mpr ⟨_, hd, hh⟩).symm

end ZilberPink.OrbitDescent
