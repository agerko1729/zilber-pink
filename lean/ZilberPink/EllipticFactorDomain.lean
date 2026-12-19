import ZilberPink.EllipticFactorPattern
import ZilberPink.EllipticFactorDescent

/-!
# Computing the generic orbit dimension from correspondence constraints
-/

namespace ZilberPink.Legendre.Factors

open Set Coordinates AffineLine
noncomputable section

variable {I X : Type} [Finite I] [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ}
    {M : ProjectiveModel X n} {f : I → X → Space twice}
    {W : WeightedVariation M 1} (P : Parameters W (values f))
include P

theorem Parameters.domain_le_card (Y : Subvariety X) : W.V.data.a Y ≤ Nat.card I := by
  obtain ⟨x,_,he⟩ := (W.V.domain_isGreatest Y).1
  rw [← he,P.rank]
  exact Int.ofNat_le.mpr (parameterClasses_le _)

theorem Parameters.domain_le_of_pattern {Y : Subvariety X} {u : I → ℂ} (h : Pattern f Y u) :
    W.V.data.a Y ≤ (parameterClasses u).ncard := by
  obtain ⟨x,hx,he⟩ := (W.V.domain_isGreatest Y).1
  rw [← he,P.rank]
  exact Int.ofNat_le.mpr (h.classes_le hx)

variable (hf : ∀ i, M.RegularInCharts PeriodSquare.L (f i))
include hf

theorem Parameters.domain_pattern (Y : Subvariety X) :
    ∃ x ∈ (Y : Set X), Pattern f Y (values f x) ∧
      W.V.data.a Y = (parameterClasses (values f x)).ncard := by
  obtain ⟨x,hx,h⟩ := exists_pattern hf Y
  exact ⟨x,hx,h,le_antisymm (P.domain_le_of_pattern h)
    ((P.rank x).symm.le.trans ((W.V.domain_isGreatest Y).2 ⟨x,hx,rfl⟩))⟩

theorem Parameters.domain_le_iff (Y : Subvariety X) (k : ℤ) :
    W.V.data.a Y ≤ k ↔ ∃ u, Pattern f Y u ∧ (parameterClasses u).ncard ≤ k := by
  constructor
  · intro h
    obtain ⟨x,_,hp,he⟩ := P.domain_pattern hf Y
    exact ⟨_,hp,he.symm.le.trans h⟩
  rintro ⟨u,hp,he⟩
  exact (P.domain_le_of_pattern hp).trans he

theorem Parameters.special_iff_maximal_pattern (hs : M.Smooth) (Y : Subvariety X) :
    Y ∈ W.V.data.special ↔ ∃ k : ℤ, Y ∈ maximalMembers
      {Z | ∃ u, Pattern f Z u ∧ (parameterClasses u).ncard ≤ k} := by
  constructor
  · intro h
    refine ⟨W.V.data.a Y,(P.domain_le_iff hf Y _).mp le_rfl,fun Z hZ hlt => ?_⟩
    exact (W.V.domain_lt_of_special_smooth hs h hlt).not_ge ((P.domain_le_iff hf Z _).mpr hZ)
  rintro ⟨k,hY,hm⟩ Z hlt he
  have h := (P.domain_le_iff hf Y _).mpr hY
  rw [W.V.domain_eq_smooth hs hlt.le he.symm] at h
  exact hm Z ((P.domain_le_iff hf Z _).mp h) hlt

end
end ZilberPink.Legendre.Factors
