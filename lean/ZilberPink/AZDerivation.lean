import ZilberPink.AYMonodromy
import Mathlib.Algebra.Lie.Derivation.Killing

/-!
# Inner derivations of the moving bracket

Over every characteristic-zero coefficient field, all
derivations of the moving bracket come uniquely from
the moving representation itself.
-/

namespace ZilberPink.Coordinates.Variation.MonodromySplit

open Arithmetic

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} {V : Variation M r} {hs : M.Smooth} {z : X}
    (D : V.MonodromySplit hs z) {K : Type*} [Field K] [CharZero K]

theorem existsUnique_inner (A : Square K D.s)
    (ha : ∀ x y, A.mulVec (D.E.br K x y) = D.E.br K (A.mulVec x) y + D.E.br K x (A.mulVec y)) :
    ∃! x, D.E.adjointMap K x = A := by
  haveI := D.isKilling_movingLie K
  let e := D.movingLieEquiv K
  let f := e.conj A.mulVecLin
  have hf (x) : f (e x) = e (A.mulVec x) := by
    change e (A.mulVec (e.symm (e x))) = _
    rw [e.symm_apply_apply]
  have hb (x y) : e (D.E.br K x y) = ⁅e x, e y⁆ := D.movingLieEquiv_br K x y
  let F : LieDerivation K (D.movingLie K) (D.movingLie K) :=
    { toLinearMap := f
      leibniz' x y := by
        obtain ⟨a,rfl⟩ := e.surjective x
        obtain ⟨b,rfl⟩ := e.surjective y
        rw [← hb, hf, ha, map_add, hb, hb, hf, hf, sub_eq_add_neg, lie_skew, add_comm] }
  obtain ⟨v, hv⟩ := LieDerivation.IsKilling.exists_eq_ad F
  obtain ⟨x, rfl⟩ := e.surjective v
  have he : D.E.adjointMap K x = A := by
    refine Matrix.ext_iff_mulVec.mpr fun y => e.injective ?_
    rw [D.E.adjoint_mulVec, hb, ← hf]
    have hu := DFunLike.congr_fun hv (e y)
    change -⁅e y, e x⁆ = f (e y) at hu
    rwa [lie_skew] at hu
  refine ⟨x, he, fun y hy => sub_eq_zero.mp ((D.nondegenerate_killing K).1 (y-x) fun u => ?_)⟩
  rw [D.E.killing_apply, map_sub, he, hy, sub_self, zero_mul, Matrix.trace_zero]

end ZilberPink.Coordinates.Variation.MonodromySplit
