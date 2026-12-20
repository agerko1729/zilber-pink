import ZilberPink.CharacterSlideOrbit

/-! An exact comparison by a homeomorphism and one frame change on the entire ordinary fundamental group. -/

namespace ZilberPink.CharacterSlide

open Set Function Matrix Coordinates Module
noncomputable section

open Fuchsian PlaneVariation Infinitesimal AffineLine PathCover LogDegree
open Filter ScottMotion Energy.Characters MeridianOrbit
open scoped Topology Matrix.Norms.Frobenius

variable {l r : ℕ}

open Equations.Filtered

variable {P : Finset ℂ} {x : punctured P} {V : Variation (model P) r}
  {A : ℂ → Mat r} {d : Fin r → ℤ} (C : Realization V A) (hn : NormalSplit P A d)

def Matches (x : punctured P) : Prop :=
  ∀ (σ : ArithmeticAut) (y : punctured (P.image σ)), σ x.val = y.val →
    ∃ e : Change ⟨P,x⟩ ⟨P.image σ,y⟩, Slide e ∧ (∀ t ∈ P, e.map t = σ t) ∧
      ∃ M : Mat r, M.det ≠ 0 ∧ ∀ g, moved C hn σ e g * M = M * V.loopMatrices (classicalLine P) x g

theorem matches_of_countable (hm : CountableTraces V x) : Matches C hn x := by
  intro σ y hy
  obtain ⟨e,he,ht,h⟩ := exists_slide_of_countable C hn hm σ y hy
  let ρ := V.loopMatrices (classicalLine P) x
  haveI : (Arithmetic.matrixRep ρ).IsSemisimpleRepresentation := semi_loops ⟨P,x⟩ V
  exact ⟨e,he,ht,Arithmetic.matrix_match_of_trace ρ _ (fun g => (h g).symm) (moved_span C hn σ e hy)⟩

theorem Matches.spectrum (h : Matches C hn x) : PreservesSpectrum V x := by
  intro B d R hd σ y e hy
  obtain ⟨f,_,_,M,hM,hh⟩ := h σ y hy
  rw [moved_eq R hd hn σ e hy C,moved_spectrum,←moved_spectrum C hn σ f]
  unfold bettiSpectrum
  congr 1
  funext g
  exact Scott.trace_eq_of_similar ((isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hM)) (hh g)

theorem countable_iff_matches (x : punctured P) : CountableTraces V x ↔ Matches C hn x :=
  ⟨matches_of_countable C hn,fun h => (h.spectrum C hn).integral.countable⟩

theorem aligned_iff_matches (hx : IsAlgebraic ℚ x.val) : MotionAligns V x ↔ Matches C hn x :=
  (omitsDisks_iff_aligned hx).symm.trans ((omitsDisks_iff_countable hx).trans (countable_iff_matches C hn x))

theorem omitsDisks_iff_matches (x : punctured P) : OmitsDisks V x ↔ Matches C hn x :=
  (omitsDisks_iff_at x (defaultMark P)).trans ((omitsDisks_iff_countable (defaultMark_algebraic P)).trans
    ((countableTraces_iff_at (defaultMark P) x).trans (countable_iff_matches C hn x)))

theorem algebraic_iff_matches (x : punctured P) : AlgebraicMotion C hn x ↔ Matches C hn x := by
  refine ⟨fun h => matches_of_countable C hn ((countableTraces_iff_one C hn).mpr h.countable),
    fun h σ y e hy _ _ g => ?_⟩
  have ht := bettiSpectrum_integral V x
  rw [←h.spectrum C hn A d C hn σ y e hy] at ht
  obtain ⟨n,he⟩ := ht (mem_range_self g)
  rw [←he]
  simpa using isAlgebraic_algebraMap (A:=ℂ) (n:ℚ)

theorem matches_iff_moving (x : punctured P) {z : Space P} (D : V.MonodromySplit (smooth P) z)
    {T : ℂ → Mat D.s} {a : Fin D.s → ℤ} (R : Realization D.moving.variation T) (ht : NormalSplit P T a) :
    Matches C hn x ↔ Matches R ht x := by
  rw [←countable_iff_matches C hn x,←countable_iff_matches R ht x,AdjointMotion.countableTraces_iff x D]

end
end ZilberPink.CharacterSlide
