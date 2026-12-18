import ZilberPink.SpecialCountStrata
import ZilberPink.StabilizerSpecial

/-!
# Special components of an algebraic locus on stabilizer strata

On a smooth base the stabilizer count is classically upper
semicontinuous. For a Zariski closed locus, local constancy of
membership at fixed count therefore suffices for specialness of
its components.
-/

namespace ZilberPink.Coordinates.Variation

open Set

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
    {n r : ℕ} {M : ProjectiveModel X n} (V : Variation M r)
    {z : X} {Γ : Subgroup (RationalChange r)} (hΓ : V.monodromyGroup z ≤ Γ)
    (hQ : ∀ e ∈ Γ, ∀ v u, pairing (V.Q z) (e.l.mulVec v) (e.l.mulVec u) = pairing (V.Q z) v u)
    (hI : ∀ e ∈ Γ, e.integral) (hs : M.Smooth) {A : Set X}
include hQ hI hs

theorem near_periodStabilizerCount_le (x : X) :
    M.Near x (fun y => V.periodStabilizerCount hΓ y ≤ V.periodStabilizerCount hΓ x) := by
  have h : M.PlotAnalyticSet {y | V.periodStabilizerCount hΓ x + 1 ≤ V.periodStabilizerCount hΓ y} :=
    V.analytic_periodStabilizerCount hΓ hQ hI _
  exact (h.near_compl hs.2 (x := x) (Nat.not_succ_le_self _)).mono (fun _ hy => le_of_not_gt hy)

theorem special_of_stabilizer_strata (ha : IsClosed A)
    (hl : ∀ x, M.Near x (fun y =>
      V.periodStabilizerCount hΓ y = V.periodStabilizerCount hΓ x → (y ∈ A ↔ x ∈ A))) :
    maximalMembers (inside A) ⊆ V.data.special := by
  intro Z hz
  exact V.special_periodStabilizerCount hΓ hQ hI hs _
    (M.maximalMembers_of_isClosed_count_strata ha (V.near_periodStabilizerCount_le hΓ hQ hI hs) hl hz)

theorem finiteLocus_of_stabilizer_strata (ha : IsClosed A)
    (hl : ∀ x, M.Near x (fun y =>
      V.periodStabilizerCount hΓ y = V.periodStabilizerCount hΓ x → (y ∈ A ↔ x ∈ A))) :
    FiniteLocus (V.data.special ∩ inside A) ∧ locus (V.data.special ∩ inside A) = A := by
  letI := M.noetherian
  exact finiteLocus_inter_inside ha (V.special_of_stabilizer_strata hΓ hQ hI hs ha hl)

end ZilberPink.Coordinates.Variation
