import ZilberPink.CharacterSlideTwo
import ZilberPink.CharacterSlideGeneric
import ZilberPink.MotionNormalizedArithmetic

/-! Arithmetic comparison for each ordinary conjugate and the separate condition of geometric orbit finiteness. -/

namespace ZilberPink.CharacterSlide

open Set Function Matrix Coordinates Module
noncomputable section

open Fuchsian PlaneVariation Infinitesimal AffineLine PathCover LogDegree
open Filter ScottMotion Energy.Characters MeridianOrbit
open scoped Topology Matrix.Norms.Frobenius

variable {l r : ℕ}

open Equations.Filtered Equations.Filtered.Exceptional

variable {P : Finset ℂ} (V : Variation (model P) r) (x : punctured P)

def allCharacters := AdjointMotion.characters (chosenModel V).realization (chosenModel V).normalized x

theorem omissions_iff_matches (P : Finset ℂ) (x : punctured P) :
    OmissionTest P ↔ ∀ (r : ℕ) (V : Variation (model P) r), Matches (chosenModel V).realization (chosenModel V).normalized x := by
  constructor
  · intro h r V
    exact (omitsDisks_iff_matches _ _ x).mp (h.omits V x)
  intro h
  apply (omissionTest_iff_all P).mpr
  exact fun r V => omitsDisks_change ((omitsDisks_iff_matches _ _ x).mpr (h r V)) (defaultMark P)

theorem omissions_iff_finite {u : Vec l} (hi : Injective u) (hu : Finset.univ.image u = P)
    (ha : u ∉ lowTuples l l) (x : punctured P) :
    OmissionTest P ↔ ∀ (r : ℕ) (V : Variation (model P) r), (allCharacters V x).Finite := by
  rw [omissions_iff_matches P x]
  refine forall_congr' fun r => forall_congr' fun V => ?_
  rw [allCharacters,all_characters_iff_cyclic,←countable_iff_matches]
  exact ⟨fun h => ⟨h,cyclic_off_low V hi hu ha x⟩,And.left⟩

theorem threePoint_iff_singleton (hn : P.card = 2) (x : punctured P) :
    ThreePointConnections ↔ ∀ (r : ℕ) (V : Variation (model P) r),
      allCharacters V x = {fun g => (V.loopMatrices (classicalLine P) x g).trace} := by
  rw [←omissionTest_iff_threePoint hn,omissions_iff_matches P x]
  refine forall_congr' fun r => forall_congr' fun V => ?_
  exact (countable_iff_matches _ _ x).symm.trans (singleton_iff_countable V _ _ x hn.le).symm

end
end ZilberPink.CharacterSlide
