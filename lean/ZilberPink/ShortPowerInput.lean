import ZilberPink.PairLossPeriod
import ZilberPink.ABZExceptional
import ZilberPink.PeriodExcessOptima

/-!
# Testing optimal finiteness up to a given dimension

The inputs may be singular. Regular pullbacks to
models of the prescribed dimension detect exactly
finiteness on these inputs.
-/

namespace ZilberPink.Coordinates.ShortPower

open Set Function
noncomputable section
variable {A B : ModelObj} {r : ℕ} {d : ℕ} {V : Variation B.M r}

def Inputs (d : ℕ) (V : Variation B.M r) : Prop :=
  ∀ Y : Subvariety B.X, sdim Y ≤ d → (optima V.data.e (inside (Y : Set B.X))).Finite

theorem Inputs.pullback (h : Inputs d V) {f : A.X → B.X} (hf : A.M.RegularInCharts B.M f)
    (hd : sdim (whole A.X) ≤ d) : (V.pullback hf).FiniteOptima := by
  have hm (Y : Subvariety A.X) : sdim (hf.imageClosure Y) ≤ d :=
    ((hf.sdim_imageClosure_le Y).trans ((sdim_strictMono A.smooth.1).monotone (le_whole Y))).trans hd
  intro T hT
  have he := hf.pullback_induction V B.smooth (Allowed := fun _ => True) (P := fun _ => True) (Q := fun _ => True)
    (fun _ _ _ _ _ => trivial) (fun Y _ => ⟨hf.exceptional_lt Y,trivial⟩)
    (fun Y _ => ⟨h _ (hm Y),fun _ _ => trivial⟩) (fun _ _ _ _ _ _ => trivial) hT trivial
  exact he.1

theorem inputs_iff : Inputs d V ↔ ∀ (A : ModelObj) (f : A.X → B.X) (hf : A.M.RegularInCharts B.M f),
    sdim (whole A.X) ≤ d → (V.pullback hf).FiniteOptima := by
  refine ⟨fun h _ _ hf hd => h.pullback hf hd,fun h Y hd => ?_⟩
  letI := B.M.noetherian
  apply finite_optima_of_local_drops Y.isClosed
  intro Z hZ
  obtain ⟨S⟩ := B.exists_smoothPiece Z
  have hs : sdim (whole S.B.X) ≤ d := by
    rw [S.dimension_of_whole]
    exact ((sdim_strictMono B.smooth.1).monotone hZ).trans hd
  exact S.source_drops_of_nondense V
    ((V.pullback S.regular).numerical_nondense_of_finiteOptima (h S.B S.val S.regular hs))

end
end ZilberPink.Coordinates.ShortPower
