import ZilberPink.PeriodSliceLift
import ZilberPink.PeriodExcessOptima
import ZilberPink.ACLFlag

/-!
# Transferring optimal finiteness along the equal-period correspondence
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace Variation

variable {A : ModelObj} {r : ℕ} (V : Variation A.M r)

theorem finiteOptima_of_matching_ranks {s : ℕ} {W : Variation A.M s}
    (he : ∀ x, V.pointOrbitRank x = W.pointOrbitRank x) (h : W.FiniteOptima) : V.FiniteOptima := by
  have hh : V.data.e = W.data.e := by
    funext Z
    have hk := V.domain_isGreatest Z
    rw [funext he] at hk
    exact congrArg (fun a => a - sdim Z) (hk.unique (W.domain_isGreatest Z))
  unfold FiniteOptima
  rw [hh]
  exact h

theorem exists_finite_piece_of_lower (hd : V.data.p (whole A.X) < sdim (whole A.X))
    (h : ∀ (B : ModelObj) (_ : sdim (whole B.X) < sdim (whole A.X))
      (i : B.X → A.X) (hi : B.M.RegularInCharts A.M i), Injective i → (V.pullback hi).FiniteOptima) :
    ∃ S : SmoothPiece A (whole A.X), (V.pullback S.regular).FiniteOptima := by
  obtain ⟨z⟩ := (inferInstance : Nonempty A.X)
  obtain ⟨B,C,f,g,i,hf,hg,hi,hi',hd',hb,he⟩ := V.exists_lower_period_lift z hd
  apply V.exists_finite_piece_of_dominating (Y := whole A.X) hf hd'.closure_range
  refine (V.pullback hf).finiteOptima_of_matching_ranks (fun t => ?_) ((h B hb i hi hi').regular_pullback hg B.smooth)
  exact V.pointOrbitRank_eq_of_chosen le_rfl (he t)

end Variation
end
end ZilberPink.Coordinates
