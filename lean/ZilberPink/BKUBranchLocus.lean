import ZilberPink.BKUBranchDivisors
import ZilberPink.BKUBranchPeriod
import ZilberPink.BKUCoupledFinite

/-!
# Finiteness of all atypical subvarieties dominant over both punctured lines
-/

namespace ZilberPink.Coordinates.BKU

open Function Set Filter
open scoped Topology
noncomputable section

open AffineLine DualLie

theorem smooth_plane (P Q : Finset ℂ) : ((model P).segre (model Q)).Smooth :=
  (model P).smooth_segre (model Q) (smooth P) (smooth Q)

variable {P Q : Finset ℂ} {r n : ℕ} (V : Variation (model P) r) (W : Variation (model Q) n)
    (hw : W.weight = V.weight)
variable {z : Plane P Q} {Γ : Subgroup (RationalChange (n+r))}
    (hg : (V.productSum W hw).monodromyGroup z ≤ Γ)
    (hl : (V.productSum W hw).DomainLevel (smooth_plane P Q) z Γ)

def bothDominant (P Q : Finset ℂ) : Set (Subvariety (Plane P Q)) :=
  {Y | ((model P).regular_fst (model Q)).imageClosure Y = whole (Space P) ∧
    ((model P).regular_snd (model Q)).imageClosure Y = whole (Space Q)}

theorem dim_plane (P Q : Finset ℂ) : sdim (whole (Plane P Q)) = 2 := by
  rw [← (model P).productVariety_whole (model Q),(model P).sdim_productVariety,sdim_whole,sdim_whole]
  rfl

include hl in
theorem finite_bothDominant_analytic :
    (bothDominant P Q ∩ (V.productSum W hw).atypicalByDimension hg).Finite := by
  let B : ModelObj := ⟨Plane P Q,_,(model P).segre (model Q),smooth_plane P Q⟩
  refine finite_divisors_of_period_drop B (V.productSum W hw) hg hl _ ?_ ?_
  · intro Y h
    have ht := ((model P).regular_fst (model Q)).sdim_imageClosure_le Y
    rw [h.1,sdim_whole] at ht
    change sdim (whole (Plane P Q)) ≤ sdim Y + 1
    rw [dim_plane]
    omega
  refine (V.coupled_finite W hw).subset ?_
  rintro Y ⟨⟨h₁,h₂⟩,h⟩
  exact ⟨h₁,h₂,V.branch_loss_ge_two W hw h⟩

include hl in
/-- All members including those qualifying only by the
singular-image clause. Neither projection has to be finite. -/
theorem finite_bothDominant (hp : IsProperMap ((V.productSum W hw).hodgePeriodMap hg (smooth_plane P Q))) :
    (bothDominant P Q ∩ atypical (V.productSum W hw) hg).Finite := by
  rw [atypical_eq (V.productSum W hw) hg (smooth_plane P Q) hl hp,
    Variation.atypicalBySheaf_eq _ (smooth_plane P Q) hg hl]
  exact finite_bothDominant_analytic V W hw hg hl

end
end ZilberPink.Coordinates.BKU
