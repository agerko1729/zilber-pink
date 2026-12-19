import ZilberPink.AMData
import ZilberPink.AMLoop
import ZilberPink.ATInvariant

/-!
# A bracket-preserving extension on the moving representation
-/

namespace ZilberPink.Coordinates.Variation.MonodromySplit

open Arithmetic Set

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} {V : Variation M r} {hs : M.Smooth} {z : X}
    (D : V.MonodromySplit hs z) {K Γ : Type*} [Field K] [CharZero K] [Group Γ]
    {N : Subgroup Γ} [N.Normal] (σ : N →* Square K D.s)

/-- Exact extension in the original coordinates, including the bracket. -/
structure AdjointExtension where
  action : Γ →* Module.End K (Fin D.s → K)
  restricts : ∀ (a : N), action (a : Γ) = (σ a).mulVecLin
  bracket : ∀ g x y, action g (D.E.br K x y) = D.E.br K (action g x) (action g y)

variable {σ} (B : D.moving.variation.MonodromySplit hs z) (H : MovingData σ B.E)

noncomputable def extendAdjoint
    (hi : ∀ a x, D.E.adjointMap K ((σ a).mulVec x) * σ a = σ a * D.E.adjointMap K x) :
    D.AdjointExtension σ where
  action := (D.adjointFrame B H).extension
  restricts a := by
    let F := D.adjointFrame B H
    apply LinearMap.ext
    intro x
    apply F.left.injective
    rw [F.inner]
    apply Subtype.ext
    change σ a * (F.embed x).val * σ a⁻¹ = (F.embed ((σ a).mulVec x)).val
    rw [D.adjointFrame_val, D.adjointFrame_val, ← hi, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]
  bracket g x y := by
    let F := D.adjointFrame B H
    apply F.left.injective
    exact (F.bracket g (D.adjointFrame_br B H x y)).trans (D.adjointFrame_br B H _ _).symm

variable {D}

omit [CharZero K] in
theorem AdjointExtension.conjugates (A : D.AdjointExtension σ) (g : Γ) (a : N) :
    A.action g * (σ a).mulVecLin * A.action g⁻¹ = (σ (conj N g a)).mulVecLin := by
  rw [← A.restricts a, ← A.restricts (conj N g a), ← map_mul, ← map_mul]
  rfl

end ZilberPink.Coordinates.Variation.MonodromySplit
