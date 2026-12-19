import ZilberPink.ASSeed

/-!
# Parallel transport along the diagonal
-/

namespace ZilberPink.Coordinates

open Set HodgeSum EndHodge

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}

theorem ProjectiveModel.regular_diagonal (M : ProjectiveModel X n) :
    M.RegularInCharts (M.segre M) (fun x => ⟨x, x⟩) :=
  M.regular_id.segreMk M.regular_id

namespace Variation

theorem squarePair_diagonal (V : Variation M r) {x z : X} (γ : Path (M.point x) (M.point z)) :
    (V.squarePair.transportChange (M.regular_diagonal.onPath γ)).l =
      block (V.transportChange γ).l (V.transportChange γ).l := by
  have hl : (M.regular_fst M).onPath (M.regular_diagonal.onPath γ) = γ := by
    apply Path.ext
    rfl
  have hr : (M.regular_snd M).onPath (M.regular_diagonal.onPath γ) = γ := by
    apply Path.ext
    rfl
  rw [V.squarePair_transport, hl, hr]

namespace SquareSpan

variable [IrreducibleSpace X] {V : Variation M r} {z : X} {hs : M.Smooth} (D : V.SquareSpan z hs)

noncomputable def diagonal : Variation M D.s := D.sub.variation.pullback M.regular_diagonal

theorem diagonal_transport (γ : Path (M.point z) (M.point z)) {T : Mat r} (ht : T ∈ V.loopSpan z) :
    (D.diagonal.transportChange γ).l.mulVec (D.encode T) =
      D.encode ((V.transportChange γ).l * T * (V.transportChange γ).l⁻¹) := by
  let A := V.transportChange γ
  have hi : A.l⁻¹ ∈ V.loopSpan z := by
    rw [Matrix.inv_eq_right_inv A.lv, ← V.transportChange_symm_l γ]
    exact V.loop_mem_span z γ.symm
  rw [diagonal, pullback_transportChange]
  exact D.transport_encode A.det_left_ne_zero A.det_left_ne_zero ht
    (V.loopSpan_mul z (V.loopSpan_mul z (V.loop_mem_span z γ) ht) hi) _ (V.squarePair_diagonal γ)

theorem diagonal_fixes_seed (γ : Path (M.point z) (M.point z)) :
    (D.diagonal.transportChange γ).l.mulVec D.seed = D.seed := by
  rw [seed, D.diagonal_transport γ (V.loopSpan_one z), mul_one,
    Matrix.inv_eq_right_inv (V.transportChange γ).lv, (V.transportChange γ).lv]

end SquareSpan
end Variation
end ZilberPink.Coordinates
