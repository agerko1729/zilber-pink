import ZilberPink.ODWeights

/-!
# Exact strength of the conditional comparison

When the scalar is algebraic the reflected comparisons
in WedgeComparison are vacuous. In particular this
abstract hypothesis alone has the same strength as
algebraicity of the ratios. It says nothing about how
to generate a particular filtration in a variation.
-/

namespace ZilberPink.OrbitDescent

open FlagRank

variable {ι α β : Type} [Fintype ι] [Fintype α]

theorem wedgeComparison_iff (x : Copies ι α β) : WedgeComparison x ↔ AlgebraicRatios x := by
  classical
  refine ⟨WedgeComparison.ratios, fun h l p q a hp he => ?_⟩
  let m := Fintype.card (Fin l → α → ι)
  let e := (Fintype.equivFin (Fin l → α → ι)).symm
  let H := Submodule.span ℂ {(wedge (permuted x) p ∘ e, wedge (permuted x) q ∘ e)}
  let D : PairSteps m := fun i => if i = 0 then ⊤ else if i = 1 then H else ⊥
  have hd : Antitone D := by
    refine antitone_nat_of_succ_le fun i => ?_
    rcases i with _ | _ | i <;> simp [D]
  exact ⟨m, e, D, 1, 0, hd, rfl, rfl, rfl, fun hn => (hn (h l p q a hp he)).elim⟩

end ZilberPink.OrbitDescent
