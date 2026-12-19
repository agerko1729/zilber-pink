import ZilberPink.PeriodSlicePair
import ZilberPink.PeriodSlicePieces

/-!
# A dominant smooth comparison with a variation on a smaller base
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace Variation

variable {A : ModelObj} {r : ℕ} (V : Variation A.M r)

theorem exists_lower_period_lift (z : A.X) (hd : V.data.p (whole A.X) < sdim (whole A.X)) :
    ∃ (B C : ModelObj) (f : C.X → A.X) (g : C.X → B.X) (i : B.X → A.X),
      C.M.RegularInCharts A.M f ∧ C.M.RegularInCharts B.M g ∧ B.M.RegularInCharts A.M i ∧
        Injective i ∧ DenseRange f ∧ sdim (whole B.X) < sdim (whole A.X) ∧
          ∀ t, V.chosenPeriodMap (z := z) le_rfl (f t) = V.chosenPeriodMap (z := z) le_rfl (i (g t)) := by
  obtain ⟨Y,ha,hb,he⟩ := V.exists_lower_correspondence A.smooth z hd
  obtain ⟨S⟩ := (A.product A).exists_smoothPiece Y
  obtain ⟨T⟩ := A.exists_smoothPiece ((A.M.regular_snd A.M).imageClosure Y)
  let p := ProjectiveModel.Product.fst ∘ S.val
  let q := ProjectiveModel.Product.snd ∘ S.val
  have hp : S.B.M.RegularInCharts A.M p := (A.M.regular_fst A.M).comp S.regular
  have hq : S.B.M.RegularInCharts A.M q := (A.M.regular_snd A.M).comp S.regular
  have hd' : DenseRange p := by
    have h := S.closure_projection (B := A) (A.M.regular_fst A.M)
    have heq : closure (range p) = univ := h.trans (congrArg (fun Z : Subvariety A.X => (Z : Set A.X)) ha)
    exact fun y => heq.symm.subset (mem_univ y)
  obtain ⟨D,u,v,hu,hv,hv',h⟩ := T.regular.exists_dominant_lift_of_dense hq
    (T.dense_above hq (S.closure_projection (B := A) (A.M.regular_snd A.M)))
  refine ⟨T.B,D,p ∘ v,u,T.val,hp.comp hv,hu,T.regular,T.embedding.injective,hd'.comp hv' hp.continuous,?_,?_⟩
  · rw [T.dimension_of_whole]
    exact sdim_strictMono A.smooth.1 hb
  intro t
  rw [show T.val (u t) = q (v t) from congrFun h t]
  exact he _ (S.closure_range.subset (subset_closure (mem_range_self (v t))))

end Variation
end
end ZilberPink.Coordinates
