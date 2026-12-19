import ZilberPink.BBTLegendreDomain
import ZilberPink.BBTLegendreGroup
import ZilberPink.ArithmeticFiniteness
import ZilberPink.LegendrePeriod

/-!
# Arithmetic modular level for a variation with full elliptic domain
-/

namespace ZilberPink.Coordinates.UpperCharts

open Set Legendre.Modular
noncomputable section

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n} (U : UpperCharts M)

theorem monodromy_le_level (z : X) : U.variation.monodromyGroup z ≤ level := by
  rintro e ⟨γ,rfl⟩
  exact ⟨U.variation.transportChange_integral γ,U.variation.transportChange_isometry γ⟩

variable [IrreducibleSpace X]

theorem arithmetic_level (hs : M.Smooth) (ha : U.variation.data.a (whole X) = 1) (z : X) :
    U.variation.ArithmeticLevel hs z level := by
  let V := U.variation
  have hh : V.hodgeDomain z = univ := U.hodgeDomain_eq_univ hs ha z
  have hd : V.PreservesDomain z level := by
    rintro e he _ ⟨B,hb,rfl⟩
    refine ⟨e.moveFrame he.2 B,?_,rfl⟩
    rw [hh]
    exact mem_univ _
  have hl : V.integralDomainGroup hs z ≤ level :=
    fun e he => ⟨he.1.1,V.integralDomainGroup_isometry hs z e he⟩
  refine ⟨hd,V.integralDomainGroup_relIndex hs z hd (fun _ h => h.1) (fun _ h => h.2),?_⟩
  rw [Subgroup.relIndex_eq_one.mpr hl]
  exact one_ne_zero

end
end ZilberPink.Coordinates.UpperCharts
