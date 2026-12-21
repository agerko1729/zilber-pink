import ZilberPink.BKUBranchDivisors
import ZilberPink.BKUCrossConclusion

/-!
# Atypical divisors dominant over the individual factors of a product of punctured lines
-/

namespace ZilberPink.Coordinates.BKU

open Function Set Filter
open scoped Topology
noncomputable section

open WeightedVariation LineProduct

variable {B : ModelObj} {r : ℕ} {w : ℤ} (L : List (Axis B w)) (V : Variation B.M r)
    {z : B.X} {Γ : Subgroup (RationalChange r)} (hg : V.monodromyGroup z ≤ Γ)
    (hl : V.DomainLevel B.smooth z Γ)

/-- This condition retains the separate axis images. It
does not require dominance over a pair of axes. -/
def retainingDivisors := {Y : Subvariety B.X | Retains L Y (whole B.X) ∧ sdim Y + 1 = sdim (whole B.X)}

include hl in
theorem retaining_divisors_analytic
    (hv : (sum (systems L)).V.LocalHodgeRepresentation V) (hf : (divisors L (whole B.X)).Finite) :
    (retainingDivisors L ∩ V.atypicalByDimension hg).Finite := by
  refine finite_divisors_of_period_drop B V hg hl _ (fun _ h => h.2.ge) ?_
  refine hf.subset fun Y h => represented_period_divisors L (whole B.X) hv ?_
  exact ⟨le_whole Y,h.1.1,h.1.2.ge,h.2⟩

include hl in
theorem retaining_divisors (hp : IsProperMap (V.hodgePeriodMap hg B.smooth))
    (hv : (sum (systems L)).V.LocalHodgeRepresentation V) (hf : (divisors L (whole B.X)).Finite) :
    (retainingDivisors L ∩ atypical V hg).Finite := by
  rw [atypical_eq V hg B.smooth hl hp,V.atypicalBySheaf_eq B.smooth hg hl]
  exact retaining_divisors_analytic L V hg hl hv hf

/-- Includes the external direct sum itself by reflexivity.
No condition on the orbit dimensions of the factors is needed. -/
theorem mixed_product_divisors (T : List (LineSystem w)) (V : Variation (ambient T).M r)
    {x : (ambient T).X} {Γ : Subgroup (RationalChange r)} (hg : V.monodromyGroup x ≤ Γ)
    (hl : V.DomainLevel (ambient T).smooth x Γ) (hp : IsProperMap (V.hodgePeriodMap hg (ambient T).smooth))
    (hv : (sum (systems (axes T))).V.LocalHodgeRepresentation V) :
    (retainingDivisors (axes T) ∩ atypical V hg).Finite :=
  retaining_divisors (axes T) V hg hl hp hv (mixed_divisors_finite T)

end
end ZilberPink.Coordinates.BKU
