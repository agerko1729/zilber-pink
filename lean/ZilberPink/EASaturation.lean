import Mathlib.LinearAlgebra.FreeModule.PID
import ZilberPink.EAIntegralSpan

/-!
# A split integral presentation of a rational subspace

Take the primitive ambient columns in Smith normal form.
The diagonal factors are nonzero and hence invertible over
the complex numbers. The coordinate retraction is integral.
-/

namespace ZilberPink.Coordinates

open Module Set

variable {r : ℕ}

theorem exists_integral_embedding (U : Submodule ℂ (Vec r))
    (hU : ∀ (σ : ℂ ≃+* ℂ) v, v ∈ U → σ ∘ v ∈ U) :
    ∃ (s : ℕ) (A : Matrix (Fin r) (Fin s) ℤ) (L : Matrix (Fin s) (Fin r) ℤ),
      L * A = 1 ∧ (A.map (Int.castRingHom ℂ)).mulVecLin.range = U := by
  classical
  let N := integralPoints U
  obtain ⟨s, b, c, f, d, h⟩ := N.smithNormalForm (Pi.basisFun ℤ (Fin r))
  let A : Matrix (Fin r) (Fin s) ℤ := fun i j => b (f j) i
  let l : (Fin r → ℤ) →ₗ[ℤ] (Fin s → ℤ) :=
    { toFun := fun v j => b.repr v (f j)
      map_add' := by intros; ext; simp
      map_smul' c v := by ext i; exact DFunLike.congr_fun (b.repr.map_smul c v) (f i) }
  let L := LinearMap.toMatrix' l
  let W := (A.map (Int.castRingHom ℂ)).mulVecLin.range
  have hi (j : Fin s) : d j ≠ 0 := by
    intro hz
    apply c.ne_zero j
    apply Subtype.ext
    simp only [h j, hz, zero_smul, Submodule.coe_zero]
  have hc (j : Fin s) : complexEntries (b (f j)) ∈ U := by
    have hh : complexEntries (c j).val ∈ U := (c j).property
    rw [h j, map_smul, ← Int.cast_smul_eq_zsmul ℂ] at hh
    have hn : (d j : ℂ) ≠ 0 := by exact_mod_cast hi j
    simpa [hn] using U.smul_mem (d j : ℂ)⁻¹ hh
  refine ⟨s, A, L, ?_, le_antisymm ?_ (le_of_integralPoints_le hU ?_)⟩
  · ext i j
    change (LinearMap.toMatrix' l).mulVec (b (f j)) i = (1 : Matrix (Fin s) (Fin s) ℤ) i j
    rw [LinearMap.toMatrix'_mulVec]
    change b.repr (b (f j)) (f i) = _
    simp [Finsupp.single_apply, Matrix.one_apply, f.injective.eq_iff, eq_comm]
  · rintro _ ⟨v, rfl⟩
    have he : (A.map (Int.castRingHom ℂ)).mulVecLin v = ∑ j, v j • complexEntries (b (f j)) := by
      ext i
      change ∑ j, (b (f j) i : ℂ) * v j = _
      simp [complexEntries, mul_comm]
    rw [he]
    exact U.sum_mem fun j _ => U.smul_mem _ (hc j)
  · have hb (j : Fin s) : b (f j) ∈ integralPoints W := by
      refine ⟨Pi.single j 1, ?_⟩
      change (A.map (Int.castRingHom ℂ)).mulVec (Pi.single j 1) = _
      rw [Matrix.mulVec_single_one]
      rfl
    have hl : ⊤ ≤ (integralPoints W).comap N.subtype := by
      rw [← c.span_eq]
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨j, rfl⟩
      change (c j).val ∈ integralPoints W
      rw [h j]
      exact (integralPoints W).smul_mem _ (hb j)
    exact fun v hv => hl (show (⟨v, hv⟩ : N) ∈ ⊤ from Submodule.mem_top)

end ZilberPink.Coordinates
