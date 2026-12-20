import ZilberPink.AdjointMotionFamily
import ZilberPink.ScottMotionCharacter

/-! Character sets for conjugated ordinary differential equations compared by all slides. -/

namespace ZilberPink.AdjointMotion

open Set Function Matrix Coordinates Module
noncomputable section

open Fuchsian PlaneVariation Infinitesimal AffineLine PathCover LogDegree
open ScottMotion Energy.Characters
open scoped Matrix.Norms.Frobenius

variable {P : Finset ℂ} {r : ℕ} {V : Variation (model P) r} {A : ℂ → Mat r} {d : Fin r → ℤ}
    (C : Realization V A) (h : NormalSplit P A d) (x : punctured P)

structure Transport (x : punctured P) where
  σ : ArithmeticAut
  y : punctured (P.image σ)
  e : Change ⟨P,x⟩ ⟨P.image σ,y⟩
  mark : σ x.val = y.val
  slide : MeridianOrbit.Slide e
  sites : ∀ t ∈ P, e.map t = σ t

def representation (a : Transport x) : FundamentalGroup (punctured P) x →* Mat r := moved C h a.σ a.e

def characters : Set (FundamentalGroup (punctured P) x → ℂ) :=
  range fun a g => (representation C h x a g).trace

theorem algebraic_iff : AlgebraicMotion C h x ↔ ∀ a g, IsAlgebraic ℚ (representation C h x a g).trace :=
  ⟨fun H a => H _ _ _ a.mark a.slide a.sites,fun H σ y e hy hs he => H ⟨σ,y,e,hy,hs,he⟩⟩

theorem countable_iff : CountableMotion C h x ↔ ∀ g, (traces (representation C h x) g).Countable := by
  constructor
  · intro H g
    obtain ⟨K,hK,h⟩ := H g
    refine hK.mono ?_
    rintro _ ⟨a,rfl⟩
    exact h _ _ _ a.mark a.slide a.sites
  exact fun H g => ⟨_,H g,fun σ y e hy hs he => ⟨⟨σ,y,e,hy,hs,he⟩,rfl⟩⟩

private theorem finite_coordinates :
    ∃ (I : Type) (_ : Finite I) (g : I → FundamentalGroup (punctured P) x),
      InjOn (fun χ => χ ∘ g) (characters C h x) := by
  obtain ⟨S,hs,he⟩ := finite_paths P x r
  let f := fun γ : S => FundamentalGroup.fromPath (.mk γ.val)
  refine ⟨S,hs.to_subtype,f,?_⟩
  rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩ hh
  exact funext (he _ _ fun γ hγ => congrFun hh ⟨γ,hγ⟩)

theorem characters_image (g) : (fun χ => χ g) '' characters C h x = traces (representation C h x) g := by
  rw [characters,←range_comp]
  rfl

theorem finite_characters_iff : (characters C h x).Finite ↔ ∀ g, (traces (representation C h x) g).Finite := by
  constructor
  · intro H g
    rw [←characters_image]
    exact H.image _
  intro H
  obtain ⟨I,hi,g,hg⟩ := finite_coordinates C h x
  apply Set.Finite.of_finite_image _ hg
  refine (Set.Finite.pi (fun i => H (g i))).subset ?_
  rintro _ ⟨_,⟨a,rfl⟩,rfl⟩ i _
  exact mem_range_self a

theorem countable_characters_iff : (characters C h x).Countable ↔ CountableMotion C h x := by
  rw [countable_iff]
  constructor
  · intro H g
    rw [←characters_image]
    exact H.image _
  intro H
  obtain ⟨I,hi,g,hg⟩ := finite_coordinates C h x
  refine countable_of_injective_of_countable_image hg ?_
  refine (countable_univ_pi (fun i => H (g i))).mono ?_
  rintro _ ⟨_,⟨a,rfl⟩,rfl⟩ i _
  exact mem_range_self a

end
end ZilberPink.AdjointMotion
