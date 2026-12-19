import ZilberPink.LegendreLoops
import ZilberPink.TransvectionRanks
import ZilberPink.ZilberPinkConjecture

/-!
# Period ranks of one elliptic factor and of the two-factor variation
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}

open AffineLine

theorem usual_domain : usual.variation.data.a (whole (Space twice)) = 1 := by
  have hp := usual.variation.period_le_domain (whole (Space twice))
  have ha := usual.variation.domain_le_one_low_rank (by decide) (whole (Space twice))
  rw [usual_period] at hp
  omega

theorem usual_zilberPink (z : Space twice) (Γ : Subgroup (RationalChange 2))
    (hΓ : usual.variation.monodromyGroup z ≤ Γ) (hl : usual.variation.ArithmeticLevel (smooth twice) z Γ) :
    FiniteUnion (usual.variation.atypicalByDimension hΓ) :=
  usual.variation.zilberPink_small_or_full (smooth twice) hΓ hl (Or.inl (by decide))

def pair : Variation (model triple) 4 := first.variation.directSum second.variation rfl

theorem pair_ranks (z : Space triple) :
    pair.monodromyDimension z = 6 ∧ pair.data.p (whole (Space triple)) = 1 ∧
      pair.data.a (whole (Space triple)) = 2 :=
  first.variation.independent_unipotent_ranks second.variation rfl (smooth triple)
    (le_of_eq (sdim_whole _)) first_loop second_loop z

theorem moving_ranks {z : Space triple} (D : pair.MonodromySplit (smooth triple) z) :
    D.s = 6 ∧ D.moving.variation.data.p (whole (Space triple)) = 1 ∧
      D.moving.variation.data.a (whole (Space triple)) = 2 ∧
      D.moving.variation.FullMonodromyLie (smooth triple) z :=
  first.variation.independent_unipotent_moving second.variation rfl (smooth triple)
    (le_of_eq (sdim_whole _)) first_loop second_loop D
end
end ZilberPink.Legendre
