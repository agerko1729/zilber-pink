import ZilberPink.EllipticModularSystems
import ZilberPink.EllipticModularOptima
import ZilberPink.AndreFactored

/-!
# Zilber–Pink for pairs of integral elliptic variations

No regular parameter map or period model is an input. For a
longer tuple it suffices to bound its generic orbit dimension by two.
-/

namespace ZilberPink

open Coordinates Set
noncomputable section

variable {S : ModelObj}

namespace Legendre.Factors

variable {k : ℕ} {V : Fin k → Variation S.M 2} (h : ∀ i, (V i).IsElliptic)

theorem ellipticSum_finite_optima {A : Set S.X} (hA : IsClosed A)
    (ha : ∀ Y ∈ maximalMembers (inside A), (ellipticSum h).V.data.a Y ≤ 2) :
    (optima (ellipticSum h).V.data.e (inside A)).Finite := by
  obtain ⟨U,hU⟩ := ellipticSum_presentation h S.smooth
  exact finite_optima_of_modular_ranks U hU hA ha

theorem ellipticSum_finiteOptima (ha : (ellipticSum h).V.data.a (whole S.X) ≤ 2) :
    (ellipticSum h).V.FiniteOptima :=
  fun _ hA => ellipticSum_finite_optima h hA fun Y _ => ((ellipticSum h).V.domain_mono (le_whole Y)).trans ha

theorem ellipticSum_zilberPink (ha : (ellipticSum h).V.data.a (whole S.X) ≤ 2) :
    Variation.PullbackZilberPink (A:=S) (ellipticSum h).V :=
  (ellipticSum h).V.pullbackZilberPink_iff.mpr (ellipticSum_finiteOptima h ha)

end Legendre.Factors

namespace Coordinates.Variation.IsElliptic

open Legendre.Factors

variable {V W : Variation S.M 2} (hV : V.IsElliptic) (hW : W.IsElliptic)

theorem finiteOptima_pair : (V.directSum W (hV.1.trans hW.1.symm)).FiniteOptima := by
  let A : Fin 2 → Variation S.M 2 := ![V,W]
  have h (i : Fin 2) : (A i).IsElliptic := by fin_cases i <;> assumption
  have he : ellipticSum h = hV.weighted.plus hW.weighted := by
    unfold ellipticSum joint
    rw [List.ofFn_succ,List.ofFn_succ,List.ofFn_zero,WeightedVariation.sum,WeightedVariation.sum_singleton]
    rfl
  have hh := ellipticSum_finiteOptima h (ellipticSum_domain_le h S.smooth (whole S.X))
  rw [he] at hh
  exact hh

theorem zilberPink_pair : Variation.PullbackZilberPink (A:=S) (V.directSum W (hV.1.trans hW.1.symm)) :=
  (V.directSum W _).pullbackZilberPink_iff.mpr (hV.finiteOptima_pair hW)

theorem factored_pair {z : S.X} {Γ : Subgroup (RationalChange 4)}
    {hΓ : (V.directSum W (hV.1.trans hW.1.symm)).monodromyGroup z ≤ Γ}
    (hl : (V.directSum W (hV.1.trans hW.1.symm)).DomainLevel S.smooth z Γ)
    {T : Type} [TopologicalSpace T] {m : ℕ} {N : ProjectiveModel T m}
    (F : (V.directSum W (hV.1.trans hW.1.symm)).AlgebraicPeriodFactor S.smooth hΓ N) :
    FiniteUnion F.imageAtypical :=
  F.imageAtypical_finiteUnion hl (hV.finiteOptima_pair hW)

end Coordinates.Variation.IsElliptic

end
end ZilberPink
