import ZilberPink.SpinJetCanonical
import ZilberPink.SpinGlobalCriterion
import ZilberPink.EllipticMotionConclusion

/-!
# Integral ordinary conjugate trace spectra through rank three

The punctures can be arbitrary complex numbers. The argument applies
to both rationally isotropic and anisotropic ternary polarizations.
-/

namespace ZilberPink.Fuchsian.SpinSquare

open Matrix Coordinates Set Function Filter
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

open AffineLine PathCover ScottMotion Infinitesimal Infinitesimal.Equations.Filtered
variable {P : Finset ℂ}

theorem omits_three (V : Variation (model P) 3) (w : punctured P) : OmitsDisks V w := by
  by_cases h : V.data.p (whole (Space P)) = 0
  · exact EllipticMotion.of_period_zero h
  have hn : 0 < V.data.p (whole (Space P)) := lt_of_le_of_ne (Int.natCast_nonneg _) (Ne.symm h)
  obtain ⟨n,hw,hs⟩ := exists_shift hn
  let W := V.tateShift n
  obtain ⟨A,C,_,ha,hC⟩ := W.exists_regular_realization
  have hc := localCorrections hw hs (hn.trans_le (V.period_le_shift n _)) (C.regular_of_logarithmicEnds ha) hC
  exact Legendre.EllipticMotion.of_same (omitsDisks_of_localCorrections C ha hc w) rfl

variable {r : ℕ} {V : Variation (model P) r}

theorem of_rank_le_three (V : Variation (model P) r) (hr : r ≤ 3) (w : punctured P) : OmitsDisks V w := by
  rcases hr.lt_or_eq with h | rfl
  · exact EllipticMotion.of_rank_le_two V (by omega) w
  exact omits_three V w

theorem integral_spectra_le_three {A : ℂ → Mat r} (C : Realization V A) (hA : LogarithmicEnds P A)
    (hr : r ≤ 3) : IntegralSpectra P A :=
  (omitsDisks_iff_spectra C hA (EllipticMotion.analytic_conjugates (C.regular_of_logarithmicEnds hA))).mp
    (of_rank_le_three V hr (defaultMark P))

theorem realization_le_three (V : Variation (model P) r) (hr : r ≤ 3) :
    Nonempty (V.MovingLoopRealization (smooth P)) :=
  EllipticMotion.realization_of_omission (of_rank_le_three V hr (defaultMark P))

end
end ZilberPink.Fuchsian.SpinSquare
