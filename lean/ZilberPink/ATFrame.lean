import ZilberPink.ATColumns
import ZilberPink.ATMatrixSpan
import ZilberPink.ATBasis
import ZilberPink.AJLie

/-!
# The matrix action in saturated coordinates
-/

namespace ZilberPink.Arithmetic

open Coordinates Set

variable {K Γ : Type*} [Field K] [Group Γ] {N : Subgroup Γ} [N.Normal] {r t : ℕ}

structure MovingData (σ : N →* Square K r) (E : IntegralEmbedding (r * r) t) : Prop where
  separates : TraceSeparates σ
  invariant : ∀ (g : Γ) (n : N), (σ (conj N g n)).trace = (σ n).trace
  tangent : ∀ A, Tangent K (range σ) A ↔ A ∈ (E.asMatrix K).range

namespace MovingData

variable {σ : N →* Square K r} {E : IntegralEmbedding (r * r) t} (D : MovingData σ E)

include D in
theorem matrix_mem (x : Fin t → K) : E.asMatrix K x ∈ matrixSpan σ := by
  change E.asMatrix K x ∈ (matrixSpan σ).toSubmodule
  rw [matrixSpan_eq]
  exact tangent_mem_span ((D.tangent _).mpr ⟨x, rfl⟩)

noncomputable def frame : (nativeTraceData σ D.separates D.invariant).TangentFrame (Fin t → K) where
  embed := (E.asMatrix K).codRestrict (matrixSpan σ).toSubmodule D.matrix_mem
  back := (E.asVector K).comp (matrixSpan σ).val.toLinearMap
  left := E.left_asMatrix K
  tangent A := by
    change _ ↔ Tangent K (range (matrixSpanRep σ)) A
    rw [tangent_iff_spanRep, D.tangent]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x, rfl⟩
    rintro ⟨x, h⟩
    exact ⟨x, Subtype.ext h⟩

noncomputable def action : Γ →* Module.End K (Fin t → K) := D.frame.extension

theorem inner (n : N) (x : Fin t → K) :
    E.asMatrix K (D.action (n : Γ) x) = σ n * E.asMatrix K x * σ n⁻¹ :=
  congrArg Subtype.val (D.frame.inner n x)

include D in
theorem br_matrix (x y : Fin t → K) :
    E.asMatrix K (E.br K x y) = E.asMatrix K x * E.asMatrix K y - E.asMatrix K y * E.asMatrix K x := by
  apply E.asMatrix_asVector K
  apply (D.tangent _).mp
  apply Tangent.bracket ((D.tangent _).mpr ⟨x, rfl⟩) ((D.tangent _).mpr ⟨y, rfl⟩)
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
  exact ⟨a * b, map_mul σ a b⟩

theorem bracket (g : Γ) (x y : Fin t → K) :
    D.action g (E.br K x y) = E.br K (D.action g x) (D.action g y) := by
  apply (E.left_asMatrix K).injective
  rw [D.br_matrix]
  have h : D.frame.embed (E.br K x y) = D.frame.embed x * D.frame.embed y - D.frame.embed y * D.frame.embed x :=
    Subtype.ext (D.br_matrix x y)
  exact congrArg Subtype.val (D.frame.bracket g h)

end MovingData
end ZilberPink.Arithmetic
