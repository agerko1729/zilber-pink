import ZilberPink.CauchyWeightedNorm
import ZilberPink.WeightedPlaneEstimate
import ZilberPink.CauchyExtension

/-!
# Solving the perturbed derivative equation on test functionals
-/

namespace ZilberPink.RiemannCover

open Function Set Filter
open scoped Topology
noncomputable section

namespace CauchySystem

open Energy MeasureTheory
variable {Ω ι : Type} [Fintype ι] [TopologicalSpace Ω] {A : PlaneAtlas Ω}

open WeightedPlane
variable [MeasurableSpace Ω] [BorelSpace Ω] [T2Space Ω]

theorem operator_estimate (C : Coeff A ι) :
    ∃ n, ∀ f, ‖lifts (lift n) f‖ ≤ ‖lifts (lift (n+1)) (op C f)‖ := by
  obtain ⟨c,hc,h⟩ := bound_terms C
  refine absorb lift (diff A plus) (op C) estimate_norm hc fun n f i => ?_
  change ‖lift (n+1) (diff A plus (f i) - (diff A plus (f i) - terms C f i))‖ ≤ _
  rw [sub_sub_cancel]
  exact h n f i

theorem exists_solution (C : Coeff A ι) (i : ι) (b : tests A) :
    ∃ S : Functional A ι, Bounded S ∧ S.comp (op C) = component i b := by
  obtain ⟨n,hn⟩ := operator_estimate C
  obtain ⟨c,hc,h⟩ := component_le i b
  let L := lifts (ι := ι) (lift (A := A) (n+1))
  obtain ⟨S,hS,he⟩ := bounded_extension (L.comp (op C)) (component i b) hc
    (fun f => (h n f).trans (mul_le_mul_of_nonneg_left (hn f) hc))
  refine ⟨S.toLinearMap.comp L,⟨n+1,c,hc,?_⟩,LinearMap.ext he⟩
  exact fun f => (S.le_opNorm (L f)).trans (mul_le_mul_of_nonneg_right hS (norm_nonneg _))

end CauchySystem
end
end ZilberPink.RiemannCover
