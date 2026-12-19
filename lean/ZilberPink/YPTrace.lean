import ZilberPink.YPPlane
import ZilberPink.YFFinite

/-!
# Short traces of representations of the fundamental group

The choice of generators depends only on the marked
punctured plane and the scale. The infimum is taken
over metrics on the path cover.
-/

namespace ZilberPink.PathCover

open Set Energy Energy.Hermitian Energy.Cut

variable (P : Finset ℂ) (w : punctured P)

theorem punctured_scale (hn : P.Nonempty) :
    ∃ t, PuncturedLine (puncturedCover P w) P (point w) t :=
  exists_scale rfl (punctured_rightDeck P w) hn (point w)

variable (hn : P.Nonempty) {t : ℝ} (ht : 0 ≤ t)
    (hs : ∀ z ∈ insert w.val P, ‖z‖ ≤ Real.exp t)
    (hg : ∀ z ∈ insert w.val P, ∀ u ∈ insert w.val P, z ≠ u → Real.exp (-t) ≤ dist z u)

include hn ht hs hg

theorem punctured_line : PuncturedLine (puncturedCover P w) P (point w) t :=
  ⟨rfl,punctured_rightDeck P w,ht,hn,hs,hg⟩

theorem short_traces :
    ∃ S : Set (FundamentalGroup (punctured P) w),
      Generators (puncturedCover P w) P (point w) (sizeScale P.card t) (gapScale P.card t) S ∧
      ∀ (r : ℕ) (ρ : FundamentalGroup (punctured P) w →* Mat r)
        (v : List (FundamentalGroup (punctured P) w)), (∀ a ∈ v, a ∈ alphabet S) →
        Real.log (1 + ‖(ρ v.prod).trace‖) ≤ Real.log (1 + r) +
          v.length * coefficient P.card t * Real.sqrt (compactEnergy (puncturedCover P w) ρ P t) :=
  (punctured_line P w hn ht hs hg).short_traces

theorem finite_characters (r : ℕ) (E : ℝ) :
    (energyCharacters (puncturedCover P w) P t r E).Finite :=
  (punctured_line P w hn ht hs hg).finite_characters r E

end ZilberPink.PathCover
