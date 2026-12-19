import ZilberPink.ABATorus
import ZilberPink.ABABlock

/-!
# Full infinitesimal monodromy for an external direct sum
-/

namespace ZilberPink.Coordinates.Variation

open HodgeSum

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [IrreducibleSpace X] [IrreducibleSpace Y]
    {n m r s : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel Y m} (V : Variation M r) (W : Variation N s)
    (hw : W.weight = V.weight) {hs : M.Smooth} {ht : N.Smooth} {x : X} {y : Y}

theorem productSum_fullMonodromyLie (hv : V.FullMonodromyLie hs x) (hw' : W.FullMonodromyLie ht y)
    (u : M.Product N) : (V.productSum W hw).FullMonodromyLie (M.smooth_segre N hs ht) u := by
  let J := V.productSum W hw
  apply (J.fullMonodromyLie_iff_torus (M.smooth_segre N hs ht) u).mpr
  intro t
  have hl := (W.polarized _ _ (W.covers t.snd)).basis
  have hr := (V.polarized _ _ (V.covers t.fst)).basis
  rw [hodgeTorus_eq_range _ _ _ (J.polarized _ _ (J.covers t)).basis]
  rintro _ ⟨z,rfl⟩
  change torusOperator W.weight (Fin.append W.label V.label) (block (W.H t.snd t.snd) (V.H t.fst t.fst)) z ∈ _
  rw [torus_block _ _ _ hl hr]
  apply V.productSum_algebraicMonodromy W hw t
  · rw [hw]
    exact hv.torus_le_at t.fst (torusOperator_mem _ _ _ hr z.property)
  · exact hw'.torus_le_at t.snd (torusOperator_mem _ _ _ hl z.property)

end ZilberPink.Coordinates.Variation
