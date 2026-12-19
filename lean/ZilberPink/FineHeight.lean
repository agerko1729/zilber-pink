import ZilberPink.FineSpecializationHeight
import ZilberPink.FineRelations
import ZilberPink.FineAlgebraic

/-!
# The height cost of every lift from the fine polydisk

The field of the algebraic point need not have bounded
degree. The estimates hold in every common number field
containing the coefficients and coordinates.
-/

namespace ZilberPink.Precision.Locus

open Filter Metric Coordinates Separation MvPolynomial
open scoped Topology
noncomputable section

variable {n : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ} {x : ℕ → Vec n}
    (N : MaximalSystem L u x)

namespace MaximalSystem

def LiftBound (a : ℕ) (j : Fin (dimension N.s) ↪ Fin n) (R : ℝ) (b : ℕ) : Prop :=
  ∃ (K : CoeffField) (_ : NumberField K), Module.finrank ℚ K ≤ b ∧
    ∀ (J : CoeffField) [NumberField J], K ≤ J → ∀ (y : Fin n → J),
      (algebraMap J ℂ ∘ y) ∈ PrimeChart.locus (N.prime a) →
      (algebraMap J ℂ ∘ y) ∘ j ∈ ball (x a ∘ j) R → ∀ H : ℕ,
        (∀ i, HeightLE (y (j i)) H) → ∀ i, HeightLE (y i) (b*(1+H))

variable {κ : ℝ} {j : Fin (dimension N.s) ↪ Fin n}
    (hu : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop)
    (hm : ∀ i, Moderate L u g (fun a => x a i))

include hu hm

theorem exists_liftBound (hj : IndependentResidue L u g (fun a => x a ∘ j)) (hκ : g < κ) :
    ∃ b : ℕ → ℕ, Subpower L b u ∧ ∀ᶠ a in (L : Filter ℕ), N.LiftBound a j (fineRadius u κ a) (b a) := by
  choose p hp he using N.fine_relation hu hm hj hκ
  obtain ⟨b,hb,h⟩ := exists_common_budget (p := fun a i => p i a) hu.2 hp
  let c := fun a => liftCost (dimension N.s) (b a)
  refine ⟨fun a => max (b a) (c a),hb.max (subpower_liftCost hu.2 hb _),?_⟩
  filter_upwards [h,eventually_all.mpr he] with a h he
  obtain ⟨K,fK,D,hk,hd,hd',h⟩ := h
  refine ⟨K,fK,hk.trans (le_max_left _ _),fun J fJ hle y hy hv H hH i => ?_⟩
  letI := fJ
  have hb := heightLE_specialization (p := p i a) (t := y ∘ j) (h i).1 hd hd' (h i).2 hle hH
    ((he i).1 _ hv) ((he i).2 _ hy)
  exact hb.mono (Nat.mul_le_mul_right (1+H) (le_max_right _ _))

theorem fine_sheets_with_height (hg : Gap L u g x) :
    ∃ j : Fin (dimension N.s) ↪ Fin n, IndependentResidue L u g (fun a => x a ∘ j) ∧
      ∀ κ : ℝ, g < κ → ∃ b : ℕ → ℕ, Subpower L b u ∧
        ∀ᶠ a in (L : Filter ℕ), Nonempty (N.FineSheet a j (fineRadius u κ a)) ∧
          N.AlgebraicRows a ∧ N.LiftBound a j (fineRadius u κ a) (b a) := by
  obtain ⟨j,hj,h⟩ := N.independent_fine_sheets hu hm hg
  refine ⟨j,hj,fun κ hκ => ?_⟩
  obtain ⟨b,hb,he⟩ := N.exists_liftBound hu hm hj hκ
  exact ⟨b,hb,(h κ hκ).and (N.eventually_algebraicRows.and he)⟩

end MaximalSystem
end
end ZilberPink.Precision.Locus
