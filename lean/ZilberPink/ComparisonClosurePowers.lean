import ZilberPink.ComparisonClosureHeight
import ZilberPink.BFArithmetic
import ZilberPink.ABZPowers

/-!
# Simultaneous arithmetic pullbacks and external powers

Height comparison on each external power over a point
suffices on all simultaneous equivariant pullbacks. The
exponent need not be uniform in the number of factors.
-/

namespace ZilberPink.Coordinates.ModelObj

open WeightedVariation
noncomputable section

variable {S B : ModelObj} {w : ℤ} {W : WeightedVariation B.M w} {U : WeightedVariation S.M w}

/-- Full marked height comparison separately on the ordinary powers. -/
def HeightPowers (B : ModelObj) {w : ℤ} (W : WeightedVariation B.M w) : Prop :=
  ∀ k, (origin.joint B W k).V.HasHeightComparison

variable {hB : B.M.StableOverAlgebraics} (h : B.ArithmeticPullbacks W hB S U)
    (hS : S.M.StableOverAlgebraics) (hh : B.HeightPowers W)

include h hS hh in
theorem ArithmeticPullbacks.heightComparison : U.V.HasHeightComparison := by
  obtain ⟨L,rfl,hL⟩ := h hS
  choose f hf he ha using fun j : Fin L.length => hL (L.get j) (L.get_mem j)
  have hl : List.ofFn (fun j => WeightedVariation.pullback (hf j) W) = L := by
    simp only [he,List.ofFn_get]
  let g : S.X → origin.X := fun _ => Classical.arbitrary origin.X
  have hg : S.M.RegularInCharts origin.M g := S.M.regular_const origin.M _
  have ht := S.pullback_joint_powerMap origin B W hg hf
  rw [hl] at ht
  rw [← ht]
  apply (hh L.length).pullback_equivariant (S.regular_powerMap origin B hg hf)
    hS (origin.power_stable B origin_stable hB _)
  exact fun σ => S.powerMap_act origin B hS origin_stable hB σ (fun _ => Subsingleton.elim ..) (fun j => ha j σ)

include h hS hh in
theorem ArithmeticPullbacks.heightPowers : S.HeightPowers U := fun k =>
  (h.joint origin_stable hS k).heightComparison (origin.power_stable S origin_stable hS k) hh

theorem heightPowers_iff_pullbacks (hB : B.M.StableOverAlgebraics) :
    B.HeightPowers W ↔ ∀ (S : ModelObj) (U : WeightedVariation S.M w), S.M.StableOverAlgebraics →
      B.ArithmeticPullbacks W hB S U → U.V.HasHeightComparison := by
  refine ⟨fun hh _ _ hs h => h.heightComparison hs hh,fun hh k => ?_⟩
  exact hh _ _ (origin.power_stable B origin_stable hB k) ((ArithmeticPullbacks.id hB W).joint origin_stable hB k)

end
end ZilberPink.Coordinates.ModelObj
