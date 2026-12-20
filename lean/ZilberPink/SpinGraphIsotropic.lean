import ZilberPink.SpinGraphConstruct
import ZilberPink.SpinConjugateIntegral

/-!
# Ordinary conjugate spectra in rank three with a rational isotropic ray

A rational change of marking suffices. The comparison uses a local
algebraic correspondence with the Legendre line and need not lift the
monodromy integrally through the symmetric square.
-/

namespace ZilberPink.Fuchsian.SpinSquare

open Matrix Coordinates Set Function
noncomputable section

open AffineLine Filter
open scoped Topology Matrix.Norms.Frobenius
variable {P : Finset ℂ} {V : Variation (model P) 3}

open PathCover ScottMotion Infinitesimal.Equations.Filtered
variable {i : Space P}

theorem omits_of_isotropic (hq : Isotropic (V.Q i)) (w : punctured P) : OmitsDisks V w := by
  by_cases h : V.data.p (whole (Space P)) = 0
  · exact EllipticMotion.of_period_zero h
  have hn : 0 < V.data.p (whole (Space P)) := lt_of_le_of_ne (Int.natCast_nonneg _) (Ne.symm h)
  obtain ⟨n,hw,hs⟩ := exists_shift hn
  let W := V.tateShift n
  have hb := V.polarized i i (V.covers i)
  obtain ⟨e,he⟩ := hq.coordinates hb.symmetric_three hb.nondegenerate
  obtain ⟨A,C,_,ha,hC⟩ := W.exists_regular_realization
  obtain ⟨B,S,_,hb',hS⟩ := Legendre.usual.variation.exists_regular_realization
  obtain ⟨H⟩ := exists_branch (C:=C) (S:=S) hC hS hw hs (hn.trans_le (V.period_le_shift n _)) he
  exact Legendre.EllipticMotion.of_same (H.omitsDisks C ha S hb' w) rfl

theorem integral_spectra_of_isotropic (hq : Isotropic (V.Q i))
    {A : ℂ → Mat 3} (C : Realization V A) (hA : LogarithmicEnds P A) : IntegralSpectra P A :=
  (omitsDisks_iff_spectra C hA (EllipticMotion.analytic_conjugates (C.regular_of_logarithmicEnds hA))).mp
    (omits_of_isotropic hq (defaultMark P))

theorem realization_of_isotropic (hq : Isotropic (V.Q i)) :
    Nonempty (V.MovingLoopRealization (smooth P)) :=
  EllipticMotion.realization_of_omission (omits_of_isotropic hq (defaultMark P))

end
end ZilberPink.Fuchsian.SpinSquare
