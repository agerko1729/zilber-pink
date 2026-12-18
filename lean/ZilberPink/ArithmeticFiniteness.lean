import ZilberPink.DomainCurves
import ZilberPink.IntegralDomainGroup

/-!
# The proposed Zilber–Pink statement in the connected domain

The universal statement is open. Its arithmetic condition is
commensurability with the integral generic group preserving the
domain. Finite extensions of arithmetic groups in the generic
group are included when they preserve the domain.
-/

namespace ZilberPink.Coordinates

open Set

namespace Variation

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
    {n r : ℕ} {M : ProjectiveModel X n} (V : Variation M r) (hs : M.Smooth)
    (z : X) (Γ : Subgroup (RationalChange r))

/-- Commensurability is imposed in the given faithful rational
representation, using the integral points preserving the domain. -/
def ArithmeticLevel : Prop :=
  V.PreservesDomain z Γ ∧ Subgroup.Commensurable (V.integralDomainGroup hs z) Γ

theorem exists_arithmeticLevel :
    ∃ Γ, V.monodromyGroup z ≤ Γ ∧ V.ArithmeticLevel hs z Γ :=
  V.exists_commensurable_group hs z

variable {Γ}

theorem arithmeticLevel_of_commensurable (hd : V.PreservesDomain z Γ)
    (hc : Subgroup.Commensurable (V.integralGenericGroup hs z) Γ) : V.ArithmeticLevel hs z Γ := by
  refine ⟨hd, Subgroup.relIndex_inf_ne_zero hc.1 ?_, ?_⟩
  · rw [Subgroup.relIndex_eq_one.mpr (V.preservesDomain_iff.mp hd)]
    exact one_ne_zero
  · exact mt (Subgroup.relIndex_eq_zero_of_le_right inf_le_left) hc.2

variable {V hs z}

theorem ArithmeticLevel.domain (h : V.ArithmeticLevel hs z Γ) : V.DomainLevel hs z Γ :=
  ⟨h.1, mt (Subgroup.relIndex_eq_zero_of_le_left inf_le_left) h.2.1⟩

theorem ArithmeticLevel.extension {H : Subgroup (RationalChange r)} (h : V.ArithmeticLevel hs z H)
    (hd : V.PreservesDomain z Γ) (hle : H ≤ Γ) (hi : H.relIndex Γ ≠ 0) : V.ArithmeticLevel hs z Γ :=
  ⟨hd, Subgroup.relIndex_ne_zero_trans h.2.1 hi, mt (Subgroup.relIndex_eq_zero_of_le_left hle) h.2.2⟩

end Variation

/-- The numerical and combined finiteness conclusions at the
chosen arithmetic level. The second class uses the singular
germs of the period-image closure in the domain quotient. -/
def ArithmeticFiniteness : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [IrreducibleSpace X] (n : ℕ)
    (M : ProjectiveModel X n) (hs : M.Smooth)
    (r : ℕ) (V : Variation M r) (z : X) (Γ : Subgroup (RationalChange r))
    (hΓ : V.monodromyGroup z ≤ Γ), V.ArithmeticLevel hs z Γ →
      V.ChosenConclusion hΓ (V.hodgeSingular hΓ)

theorem DomainFiniteness.arithmetic (h : DomainFiniteness) : ArithmeticFiniteness :=
  fun X _ _ n M hs r V z Γ hΓ hl => h X n M hs r V z Γ hΓ hl.domain

end ZilberPink.Coordinates
