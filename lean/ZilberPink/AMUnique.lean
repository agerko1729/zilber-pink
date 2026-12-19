import ZilberPink.AMExtension

/-!
# Uniqueness of the bracket-preserving action

Two extensions give the same conjugation on the span of
the geometric matrices. This span contains the adjoint
embedding, which is injective.
-/

namespace ZilberPink.Coordinates.Variation.MonodromySplit.AdjointExtension

open Set Arithmetic

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} {V : Variation M r} {hs : M.Smooth} {z : X}
    {D : V.MonodromySplit hs z} {K Γ : Type*} [Field K] [CharZero K] [Group Γ]
    {N : Subgroup Γ} [N.Normal] {σ : N →* Square K D.s} (A C : D.AdjointExtension σ)

omit [CharZero K] in
theorem conjugate_span (g : Γ) (v : Fin D.s → K)
    {T : Square K D.s} (h : T ∈ Submodule.span K (range σ)) :
    A.action g (T.mulVec (A.action g⁻¹ v)) = C.action g (T.mulVec (C.action g⁻¹ v)) := by
  induction h using Submodule.span_induction with
  | mem T h =>
    obtain ⟨a, rfl⟩ := h
    exact congrArg (fun f : Module.End K (Fin D.s → K) => f v)
      ((A.conjugates g a).trans (C.conjugates g a).symm)
  | zero => simp
  | add x y _ _ hx hy => simp only [Matrix.add_mulVec, map_add, hx, hy]
  | smul c x _ hx => simp only [Matrix.smul_mulVec, map_smul, hx]

omit [CharZero K] [N.Normal] in
theorem conjugate_adjoint (g : Γ) (x v : Fin D.s → K) :
    A.action g ((D.E.adjointMap K x).mulVec (A.action g⁻¹ v)) =
      (D.E.adjointMap K (A.action g x)).mulVec v := by
  have he : A.action g (A.action g⁻¹ v) = v := by
    change (A.action g * A.action g⁻¹) v = v
    rw [← map_mul, mul_inv_cancel, map_one]
    rfl
  rw [D.E.adjoint_mulVec, A.bracket, he, D.E.adjoint_mulVec]

theorem unique (B : D.moving.variation.MonodromySplit hs z) (H : MovingData σ B.E) : A = C := by
  have he : A.action = C.action := by
    apply MonoidHom.ext
    intro g
    apply LinearMap.ext
    intro x
    let F := D.adjointFrame B H
    apply F.left.injective
    apply Subtype.ext
    rw [D.adjointFrame_val, D.adjointFrame_val]
    apply Matrix.ext_iff_mulVec.mpr
    intro v
    have hx : D.E.adjointMap K x ∈ Submodule.span K (range σ) := by
      rw [← matrixSpan_eq, ← D.adjointFrame_val B H x]
      exact (F.embed x).property
    rw [← A.conjugate_adjoint, ← C.conjugate_adjoint]
    exact A.conjugate_span C g v hx
  cases A
  cases C
  cases he
  rfl

end ZilberPink.Coordinates.Variation.MonodromySplit.AdjointExtension
