import ZilberPink.AAFPointed

/-!
# The translates of the trace covector span the dual
-/

namespace ZilberPink.Coordinates.Variation.SquareSpan

open Set

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {z : X} {hs : M.Smooth} (D : V.SquareSpan z hs)

theorem span_pointed_dual :
    Submodule.span ℂ (range fun γ : Path (M.point z) (M.point z) =>
      D.readTrace.comp (D.pointed.transportChange γ).l.mulVecLin) = ⊤ := by
  apply top_unique
  intro f _
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ f).mp
  intro g hg
  let v := (Module.evalEquiv ℂ (Vec D.s)).symm g
  have he (t : Module.Dual ℂ (Vec D.s)) : t v = g t := Module.apply_evalEquiv_symm_apply ℂ _ t g
  have hz : v = 0 := D.pointed_observable v fun γ =>
    (he (D.readTrace.comp (D.pointed.transportChange γ).l.mulVecLin)).trans
      ((Submodule.mem_dualAnnihilator g).mp hg _ (Submodule.subset_span (mem_range_self γ)))
  rw [← he f, hz, map_zero]

end ZilberPink.Coordinates.Variation.SquareSpan
