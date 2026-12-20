import ZilberPink.SpinGraphIsotropic
import ZilberPink.SpinLiftCriterion
import ZilberPink.ScottMeridian

/-!
# Infinite order at one puncture suffices in rank three
-/

namespace ZilberPink.Fuchsian.SpinSquare

open Matrix Coordinates Set Function
noncomputable section

open AffineLine PathCover RiemannCover.Inertia
open Infinitesimal.Equations.Filtered
variable {P : Finset ℂ} {V : Variation (model P) 3} {x : Space P}

theorem anisotropic_unipotent_eq_one (hn : ¬ Isotropic (V.Q x)) {g : RationalChange 3}
    (hg : g ∈ V.monodromyGroup x) (hu : IsNilpotent (g.l - 1)) : g = 1 := by
  apply RationalChange.eq_of_left_eq
  rw [RationalChange.one_l]
  by_contra hd
  apply hn
  refine isotropic_of_unipotent ?_ hu hd
  obtain ⟨γ,rfl⟩ := hg
  exact V.transportChange_isometry γ

theorem anisotropic_meridian (hn : ¬ Isotropic (V.Q x)) {b : Place} {a : (model P).Loops x}
    (ha : Meridian b (planeLoops x a)) : ∃ m : ℕ, 0 < m ∧ (V.loopChange x a)^m = 1 := by
  let A := V.integerPiMatrices x a
  have hA : IsUnit A := (Group.isUnit a).map (V.integerPiMatrices x)
  obtain ⟨m,hm,he⟩ := (growth_of_meridian V ha).quasiUnipotent
    (hA.map (Int.castRingHom ℂ).mapMatrix) A rfl
  have hg : V.loopChange x a ∈ V.monodromyGroup x := by
    rw [←V.loopChange_top]
    exact ⟨a,Subgroup.mem_top _,rfl⟩
  refine ⟨m,hm,anisotropic_unipotent_eq_one hn ((V.monodromyGroup x).pow_mem hg m) ⟨3,?_⟩⟩
  rw [RationalChange.pow_l,Variation.loopChange_left (A:=ThreePointOptima.base P),←V.integerPiMatrices_cast]
  exact he

theorem omits_of_infinite_meridian {b : Place} {a : (model P).Loops x}
    (ha : Meridian b (planeLoops x a)) (hi : ∀ m : ℕ, 0 < m → (V.loopChange x a)^m ≠ 1)
    (w : punctured P) : OmitsDisks V w := by
  apply omits_of_isotropic (i:=x) _ w
  by_contra hn
  obtain ⟨m,hm,he⟩ := anisotropic_meridian hn ha
  exact hi m hm he

end
end ZilberPink.Fuchsian.SpinSquare
