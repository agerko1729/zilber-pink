import ZilberPink.BBTSquareRestriction

/-!
# The local algebraic ring at an attained period
-/

namespace ZilberPink.Coordinates.Variation.AlgebraicPeriodFactor

open Set
noncomputable section

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T] [IrreducibleSpace X]
  {n m r : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel T m}
  {Γ : Subgroup (RationalChange r)} {V : Variation M r} {z : X}
  {hs : M.Smooth} {hΓ : V.monodromyGroup z ≤ Γ} (F : V.AlgebraicPeriodFactor hs hΓ N)

theorem not_regular_at_iff {x : X} {t : T} (he : F.f x = t) (ht : t ∈ (F.reducedImage : Set T))
    {j : Fin m} (hj : N.rep t j ≠ 0) :
    ¬ IsRegularLocalRing (N.localRing F.reducedImage ht hj) ↔ V.chosenPeriodMap hΓ x ∈ V.hodgeSingular hΓ := by
  rw [V.mem_hodgeSingular_iff hΓ hs,← F.eq_map,he]
  apply not_congr
  constructor
  · exact fun h => ⟨_,(F.regular_iff (whole X) ht hj _).mpr ⟨h,rfl⟩⟩
  rintro ⟨k,h⟩
  exact ((F.regular_iff (whole X) ht hj k).mp h).1

end
end ZilberPink.Coordinates.Variation.AlgebraicPeriodFactor
