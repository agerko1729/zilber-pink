import ZilberPink.AZBracketTest
import ZilberPink.AZTangent

/-!
# The algebraic group preserving the moving bracket

Its Lie algebra acts by inner derivations, so lies in
the monodromy Lie algebra of the moving variation.
-/

namespace ZilberPink.Coordinates.IntegralEmbedding

open Arithmetic Set

variable {r s : ℕ} (E : IntegralEmbedding (r*r) s)

def bracketGroup : Set (Mat s) := {T | T.det ≠ 0 ∧ E.PreservesBracket T}

theorem rational_bracketGroup : RationalGroup E.bracketGroup where
  equations := by
    let X : Square (MvPolynomial (Fin s × Fin s) ℚ) s := fun i j => MvPolynomial.X (i,j)
    let p := fun ijk : Fin s × Fin s × Fin s => E.bracketTest X ijk.1 ijk.2.1 ijk.2.2
    refine ⟨range p, Set.ext fun T => ?_⟩
    let f := MvPolynomial.eval₂Hom (algebraMap ℚ ℂ) (fun ij : Fin s × Fin s => T ij.1 ij.2)
    have hx : X.map f = T := by ext; simp [X, f]
    have he (i j k : Fin s) : f (p (i,j,k)) = E.bracketTest T i j k := by
      change (E.bracketTest X i).map f j k = _
      rw [← E.bracketTest_map, hx]
    refine and_congr_right fun _ => (E.preservesBracket_iff T).trans ?_
    constructor
    · rintro h _ ⟨⟨i,j,k⟩, rfl⟩
      change f (p (i,j,k)) = 0
      rw [he, h]
      rfl
    · intro h i
      ext j k
      exact (he i j k).symm.trans (h _ (mem_range_self (i,j,k)))
  one_mem := ⟨by simp, fun x y => by simp only [Matrix.one_mulVec]⟩
  mul_mem A ha B hb := by
    refine ⟨by rw [Matrix.det_mul]; exact mul_ne_zero ha.1 hb.1, fun x y => ?_⟩
    rw [← Matrix.mulVec_mulVec, hb.2 x y, ha.2, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  inverse_mem A ha := by
    have hu := isUnit_iff_ne_zero.mpr ha.1
    have h₁ := A.mul_nonsing_inv hu
    have h₂ := A.nonsing_inv_mul hu
    refine ⟨A⁻¹, ⟨(A.isUnit_nonsing_inv_det hu).ne_zero, fun x y => ?_⟩, h₁, h₂⟩
    have he := ha.2 (A⁻¹.mulVec x) (A⁻¹.mulVec y)
    simp only [Matrix.mulVec_mulVec, h₁, Matrix.one_mulVec] at he
    rw [← he, Matrix.mulVec_mulVec, h₂, Matrix.one_mulVec]

end ZilberPink.Coordinates.IntegralEmbedding

namespace ZilberPink.Coordinates.Variation.MonodromySplit

open Arithmetic EndHodge

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} {V : Variation M r} {hs : M.Smooth} {z : X}
    (D : V.MonodromySplit hs z)

theorem lie_bracketGroup_le : lie D.E.bracketGroup ⊆ lie (D.moving.variation.algebraicMonodromy z) := by
  intro A h
  have ha : Tangent ℂ D.E.bracketGroup A := by
    apply tangent_of_mem_lie
    obtain ⟨f, h₀, hf, hd⟩ := h
    exact ⟨f, h₀, hf.mono (fun _ ht => ⟨ht.1, MatrixWords.subset_affine _ ht⟩), hd⟩
  obtain ⟨v, hv, _⟩ := D.existsUnique_inner A (D.E.bracket_tangent (fun _ ht => ht.2) ha)
  have hm : pack A ∈ D.moving.variation.monodromySpace z := by
    rw [← D.bracketMatrix_range, ← D.E.structureMatrix_complex, ← hv]
    exact ⟨v, (pack_unpack _).symm⟩
  exact (pack_mem_lieSubspace (D.moving.variation.rational_algebraicMonodromy z)).mp hm

end ZilberPink.Coordinates.Variation.MonodromySplit
