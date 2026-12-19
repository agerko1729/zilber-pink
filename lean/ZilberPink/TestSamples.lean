import ZilberPink.TestAxes
import Mathlib.Data.Fintype.Pi

/-!
# Finite samples of constructible fibers with uniformly bounded cardinality
-/

namespace ZilberPink.AffineTest

open Function Set Filter
open scoped Topology
noncomputable section

open MvPolynomial

variable {I J : Type}

variable [Finite I] [Fintype J] {S : Set (I ⊕ J → ℂ)}

/-- The samples agree on equal fibers, remain nonempty on all
nonempty fibers, and retain a constructible membership test. -/
theorem Test.samples (h : Test S) :
    ∃ T : Set (I ⊕ J → ℂ), Thins T S ∧ ∃ b : ℕ, ∀ x,
      ∃ E : Finset (J → ℂ), E.card ≤ b ∧ fiber T x = ↑E := by
  classical
  obtain ⟨T,hT,b,hb⟩ := h.axes Finset.univ
  refine ⟨T,hT,∏ _ : J, b,fun x => ?_⟩
  choose E hE he using fun j => hb x j (Finset.mem_univ _)
  let F := Fintype.piFinset E
  have hf : fiber T x ⊆ ↑F := fun y hy => Fintype.mem_piFinset.mpr fun j => he j y hy
  have hc : F.card ≤ ∏ _ : J, b := by
    rw [show F = Fintype.piFinset E from rfl,Fintype.card_piFinset]
    exact Finset.prod_le_prod' fun j _ => hE j
  refine ⟨F.filter (· ∈ fiber T x),(Finset.card_filter_le _ _).trans hc,?_⟩
  ext y
  exact ⟨fun h => Finset.mem_filter.mpr ⟨hf h,h⟩,fun h => (Finset.mem_filter.mp h).2⟩
end
end ZilberPink.AffineTest
