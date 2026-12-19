import ZilberPink.AMChange
import ZilberPink.AMBracket
import ZilberPink.ATRealization

/-!
# The moving variation as its own adjoint

For the extension we use the trace of the moving system itself.
There is no invariance hypothesis on the original variation.
-/

namespace ZilberPink.Coordinates.Variation.MonodromySplit

open Arithmetic Set

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} {V : Variation M r} {hs : M.Smooth} {z : X}
    (D : V.MonodromySplit hs z) (B : D.moving.variation.MonodromySplit hs z)
    {K Γ : Type*} [Field K] [CharZero K] [Group Γ] {N : Subgroup Γ} [N.Normal]
    {σ : N →* Square K D.s} (H : MovingData σ B.E)

theorem moving_br_matrix (x y : Fin D.s → K) :
    D.E.asMatrix K (D.E.br K x y) =
      D.E.asMatrix K x * D.E.asMatrix K y - D.E.asMatrix K y * D.E.asMatrix K x := by
  obtain ⟨R, hR⟩ := V.exists_integral_monodromy_matrices z
  have h (A : Square K r) : Tangent K (range fun j => (R j).map (Int.castRingHom K)) A ↔
      A ∈ (D.E.asMatrix K).range :=
    (V.monodromy_tangent_field z D.E D.monodromy R hR K A).trans (D.E.mem_range_asMatrix K A).symm
  apply D.E.asMatrix_asVector K
  apply (h _).mp
  apply Tangent.bracket ((h _).mpr ⟨x, rfl⟩) ((h _).mpr ⟨y, rfl⟩)
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
  exact ⟨a * b, by simp only [map_mul, Matrix.map_mul]⟩

noncomputable def adjointFrame :
    (nativeTraceData σ H.separates H.invariant).TangentFrame (Fin D.s → K) where
  embed := H.frame.embed.comp (D.adjointEquiv B K).toLinearMap
  back := (D.adjointEquiv B K).symm.toLinearMap.comp H.frame.back
  left x := by
    change (D.adjointEquiv B K).symm (H.frame.back (H.frame.embed (D.adjointEquiv B K x))) = x
    rw [H.frame.left, LinearEquiv.symm_apply_apply]
  tangent A := by
    rw [← H.frame.tangent]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨D.adjointEquiv B K x, rfl⟩
    rintro ⟨u, rfl⟩
    obtain ⟨x, rfl⟩ := (D.adjointEquiv B K).surjective u
    exact ⟨x, rfl⟩

theorem adjointFrame_val (x : Fin D.s → K) :
    ((D.adjointFrame B H).embed x).val = D.E.adjointMap K x :=
  D.adjointEquiv_apply B K x

theorem adjointFrame_br (x y : Fin D.s → K) :
    let F := D.adjointFrame B H
    F.embed (D.E.br K x y) = F.embed x * F.embed y - F.embed y * F.embed x := by
  let F := D.adjointFrame B H
  apply Subtype.ext
  change (F.embed (D.E.br K x y)).val = (F.embed x).val * (F.embed y).val - (F.embed y).val * (F.embed x).val
  rw [D.adjointFrame_val, D.adjointFrame_val, D.adjointFrame_val, D.E.adjoint_br K D.moving_br_matrix]

end ZilberPink.Coordinates.Variation.MonodromySplit
