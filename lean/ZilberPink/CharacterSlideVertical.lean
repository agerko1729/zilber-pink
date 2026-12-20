import ZilberPink.CharacterSlideUniversal
import ZilberPink.CharacterSlideFamilies

/-! The pure-slide test is equivalent to a finite-index adjoint extension on the universal ordered family. -/

namespace ZilberPink.CharacterSlide

open Set Function Matrix Coordinates Module
noncomputable section

open Fuchsian PlaneVariation Infinitesimal AffineLine PathCover LogDegree
open Filter ScottMotion Energy.Characters MeridianOrbit
open scoped Topology Matrix.Norms.Frobenius

variable {l r : ℕ}

open Arithmetic Trace ClosedFamily Equations.Filtered

variable {q : ℕ} {w : ℂ} (a : domain q w)
  (V : Variation (model ((universal q w).X a).P) r)

theorem cyclic_iff_universal : Cyclic V ((universal q w).X a).w ↔ (universal q w).FiniteHodgeOrbit a V := by
  refine ⟨finite_in_family _ _ _,fun h => (finite_iff_cyclic V _).mp ?_⟩
  rw [family_iff_cast] at h
  refine h.subset ?_
  rintro χ ⟨e,he,hu,hg⟩
  obtain ⟨g,hh⟩ := realizes_slide a e he hu
  refine ⟨g,?_⟩
  dsimp only
  rw [hh]
  exact funext fun t => (hg t).symm

variable (D : V.MonodromySplit (smooth _) (mark ((universal q w).X a).w))

theorem cyclic_iff_lift :
    Cyclic V ((universal q w).X a).w ↔ Nonempty ((universal q w).VerticalLift a V D) :=
  (cyclic_iff_universal a V).trans ((universal q w).finite_iff_verticalLift a V D)

theorem characters_iff_lift {A : ℂ → Mat r} {d : Fin r → ℤ} (C : Realization V A)
    (hn : NormalSplit ((universal q w).X a).P A d) :
    (AdjointMotion.characters C hn ((universal q w).X a).w).Finite ↔
      CountableTraces V ((universal q w).X a).w ∧ Nonempty ((universal q w).VerticalLift a V D) := by
  rw [all_characters_iff_cyclic,cyclic_iff_lift a V D]

end
end ZilberPink.CharacterSlide
