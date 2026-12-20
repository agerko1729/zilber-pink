import ZilberPink.BKUFieldEndRemark
import ZilberPink.BKUFieldLineSmall
import ZilberPink.MTListSum
import ZilberPink.UpperChartsBlock

/-!
# Direct sums of arithmetic patches

The summands can use different arithmetic comparisons. After
aligning the markings, block sums give a comparison on the same
base plot. No joint monodromy hypothesis is needed.
-/

namespace ZilberPink.Coordinates

open Filter HodgeSum
open scoped Topology
noncomputable section

variable {n r s d : ℕ}
variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {M : ProjectiveModel X n}
    {x : X} {V : Variation M r} {W : Variation M s} {L : M.ImmersedPlot (whole X) x d}

namespace Variation.ArithmeticPatch

variable (D : V.ArithmeticPatch L) (E : W.ArithmeticPatch L) (hw : V.weight = W.weight)

/-- Change each marking to the one at the center before summing. -/
def centeredSum : (V.directSum W hw).ArithmeticPatch L := D.remark.directSum E.remark hw rfl

@[simp] theorem centeredSum_i : (D.centeredSum E hw).i = x := rfl

end Variation.ArithmeticPatch

namespace WeightedVariation

theorem exists_patch_sum {k : ℤ} (l : List (WeightedVariation M k))
    (h : ∀ U ∈ l, Nonempty (U.V.ArithmeticPatch L)) :
    ∃ D : (sum l).V.ArithmeticPatch L, D.i = x := by
  induction l with
  | nil =>
    let U := (empty M k).V
    have he : U.data.p (whole X) = 0 := by
      by_contra hn
      have hp : 0 < U.data.p (whole X) := lt_of_le_of_ne (Int.natCast_nonneg _) (Ne.symm hn)
      obtain ⟨i, _, _⟩ := U.adjacent_of_positive_period hp
      exact Fin.elim0 i
    exact U.exists_patch_of_period_zero he L
  | cons U l ih =>
    obtain ⟨D⟩ := h U (List.mem_cons_self ..)
    obtain ⟨E, _⟩ := ih (fun W hW => h W (List.mem_cons_of_mem _ hW))
    exact ⟨D.centeredSum E (U.weight.trans (sum l).weight.symm), rfl⟩

end WeightedVariation
end
end ZilberPink.Coordinates

namespace ZilberPink.Fuchsian

open Coordinates AffineLine

/-- The rank bound applies separately to each summand. -/
theorem exists_patch_sum_of_rank_le_three {P : Finset ℂ} (hp : ∀ t ∈ P, IsAlgebraic ℚ t)
    {k : ℤ} (l : List (WeightedVariation (model P) k)) (hr : ∀ U ∈ l, U.r ≤ 3)
    {x : Space P} {d : ℕ} (L : (model P).ImmersedPlot (whole (Space P)) x d) :
    ∃ D : (WeightedVariation.sum l).V.ArithmeticPatch L, D.i = x := by
  apply WeightedVariation.exists_patch_sum
  intro U hU
  obtain ⟨D, _⟩ := exists_patch_of_rank_le_three U.V hp (hr U hU) L
  exact ⟨D⟩

end ZilberPink.Fuchsian
