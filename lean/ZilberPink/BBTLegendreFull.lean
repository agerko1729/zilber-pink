import ZilberPink.BBTAtypical

/-!
# The atypical family for a smooth algebraic target of full domain dimension
-/

namespace ZilberPink.Coordinates.Variation.AlgebraicPeriodFactor

open Set
variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T]
  [IrreducibleSpace X] [IrreducibleSpace T] {m n r : ℕ}
  {M : ProjectiveModel X n} {N : ProjectiveModel T m} {hs : M.Smooth}
  {V : Variation M r} {z : X} {Γ : Subgroup (RationalChange r)}
  {hΓ : V.monodromyGroup z ≤ Γ}

theorem algebraicAtypical_empty_of_smooth_full (F : V.AlgebraicPeriodFactor hs hΓ N)
    (hl : V.DomainLevel hs z Γ) (ht : N.Smooth) (ha : sdim (whole T) = V.data.a (whole X)) :
    V.algebraicAtypical F.regular = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro Y ⟨_,h | h⟩
  · rw [ha,sub_self,← F.period_dimension hl Y] at h
    exact (sub_nonneg.mpr (V.period_le_domain Y)).not_gt h
  obtain ⟨x,hx⟩ := (F.regular.imageClosure Y).isIrreducible.1
  obtain ⟨j,hj⟩ : ∃ j, N.rep x j ≠ 0 := by
    by_contra! hn
    exact N.nonzero x (funext hn)
  have hm := (N.mem_coordinateSingular_iff_not_regularLocalRing hj).mpr (h x hx j hj)
  rw [N.coordinateSingular_eq_empty ht] at hm
  exact hm

end ZilberPink.Coordinates.Variation.AlgebraicPeriodFactor
