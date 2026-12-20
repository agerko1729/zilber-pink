import ZilberPink.PermutedSpinPrimitive
import ZilberPink.PermutedBlocksQuadratic
import ZilberPink.PermutedSpinSix
import ZilberPink.SpinJetResidual

/-!
# Excluding rational ternary ideals from each primitive trace test

The remaining condition at rank six includes a real quadratic
endomorphism. Its sign is allowed to change along loops.
-/

namespace ZilberPink.Fuchsian.SpinSquare.Permuted

open Matrix Coordinates Set Function Filter
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

open AffineLine ScottMotion PathCover Infinitesimal.Equations.Filtered
variable {r : ℕ} {P : Finset ℂ} {V : Variation (model P) r} {w : punctured P}

def Residual (V : Variation (model P) r) (w : punctured P) : Prop :=
  ∀ D : V.MonodromySplit (smooth P) (ClosedFamily.mark w),
    ¬ HasTernaryIdeal D ∧ (D.s = 6 → Nonempty (Multiplier D))

theorem primitive_trace (h : V ∈ PrimitiveMotion.systems P w r)
    (D : V.MonodromySplit (smooth P) (ClosedFamily.mark w)) : V.EqualLoopTraces D.moving.variation := by
  obtain ⟨E,he⟩ := h.1.2.2
  have ht := (D.loopInclusion_change (A:=ClosedFamily.plane P) E).equalLoopTraces_of_rank
    (E.rank_eq.trans D.rank_eq.symm)
  exact fun x γ => (he x γ).trans (ht x γ)

theorem residual_of_failure (h : V ∈ PrimitiveMotion.systems P w r) (hn : ¬ OmitsDisks V w) :
    Residual V w := by
  intro D
  have ht : ¬ HasTernaryIdeal D := fun hc => hn (omits_primitive D h.2.2.2 (primitive_trace h D) hc w)
  refine ⟨ht,fun hs => (split_or_multiplier D hs).resolve_left ?_⟩
  rintro ⟨J,hJ,hr⟩
  exact ht ⟨J,hJ,atom_three D J (by omega) hJ,hr⟩

end
end ZilberPink.Fuchsian.SpinSquare.Permuted

namespace ZilberPink.ScottMotion.RealSites

open Coordinates Fuchsian Fuchsian.SpinSquare.Permuted Fuchsian.Infinitesimal.Equations.Filtered TubeModel
noncomputable section

variable {P : Finset ℂ} {r : ℕ} {V : Variation (AffineLine.model P) r}

theorem residual_of_certificate_failure (hV : Sigma.mk r V ∈ primitiveList P)
    (h : ¬ RankCertificate P (equation V).w) : Residual V (defaultMark P) := by
  apply residual_of_failure (primitiveList_systems hV)
  intro hm
  exact h ((equation V).certificate_iff.mpr ((SeparatedSpectrum.hasRealSamples_iff (defaultMark_algebraic P)).mpr hm))

def residualList (P : Finset ℂ) : Finset (Σ s, Variation (AffineLine.model P) s) := by
  classical
  exact (remainingList P).filter (fun U => Residual U.2 (defaultMark P))

def ResidualCertificates : Prop :=
  ∀ P, ∀ U ∈ residualList P, RankCertificate P (equation U.2).w

theorem integral_iff_residualCertificates : IntegralConjugateTraces ↔ ResidualCertificates := by
  classical
  rw [integral_iff_remainingCertificates]
  refine ⟨fun h P U hU => h P U (Finset.mem_filter.mp hU).1,fun h P U hU => ?_⟩
  by_contra hn
  have hr := residual_of_certificate_failure (Finset.mem_filter.mp hU).1 hn
  exact hn (h P U (Finset.mem_filter.mpr ⟨hU,hr⟩))

theorem analyticZilberPink_iff_rational_of_residualCertificates (h : ResidualCertificates) :
    AnalyticZilberPink ↔ RationalPointTest :=
  analyticZilberPink_iff_rational_of_integral_traces (integral_iff_residualCertificates.mpr h)

end
end ZilberPink.ScottMotion.RealSites
