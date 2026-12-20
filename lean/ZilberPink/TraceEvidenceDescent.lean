import ZilberPink.TraceEvidenceLocal
import ZilberPink.TraceEvidenceProjection
import ZilberPink.PermutedSpinCountable

/-!
# A pullback criterion allowing additional deleted points

Testing only the residual primitive representations suffices. Neither
the cover nor the summand inclusion must descend arithmetically.
-/

namespace ZilberPink.Fuchsian.Infinitesimal.TraceEvidence

open Filter Function Set Metric PathCover Coordinates DiskFlow Matrix
open scoped Topology Matrix.Norms.Frobenius
noncomputable section
variable {r : ℕ} {P : Finset ℂ} {A B F U : ℂ → Mat r}

open Equations.Filtered PlaneVariation ScottMotion TubeModel LogDegree
variable {V : Variation (AffineLine.model P) r} {Q : Finset ℂ} {x : punctured P} {y : punctured Q}

theorem omits_of_enlarged (R : Realization V A) (hA : LogarithmicEnds P A)
    (h : P ⊆ Q) {N : Net Q A y} (hN : N.Passes) : OmitsDisks V x :=
  (Restriction.omitsDisks_iff h V x y).mp
    ((N.passes_iff_omitsDisks (Restriction.realization h R) (Restriction.logarithmic R hA)).mp hN)

/-- An absolute arithmetic connection pulls back to a horizontal
summand presentation of the original complex flat connection on a
covering curve after removing finitely many additional points. -/
def Geometric (V : Variation (AffineLine.model P) r) : Prop :=
  ∃ (A : ℂ → Mat r) (Q : Finset ℂ), P ⊆ Q ∧ Nonempty (Realization V A) ∧ LogarithmicEnds P A ∧
    ∃ (T : ModelObj) (G : T.M.CurveProjection Q) (d s : ℕ) (D : Form d s), Nonempty (Summand G D A)

theorem Geometric.omits (h : Geometric V) (x : punctured P) : OmitsDisks V x := by
  obtain ⟨A,Q,hQ,⟨R⟩,hA,T,G,d,s,D,⟨H⟩⟩ := h
  have ha : AnalyticOnNhd ℂ A (punctured Q) := fun t ht => R.analytic_connection (fun he => ht (hQ he))
  obtain ⟨N⟩ := exists_net ha (defaultMark Q)
  exact omits_of_enlarged R hA hQ (H.passes N ha)

theorem Geometric.integral (h : Geometric V) (R : Realization V A)
    {e : Fin r → ℤ} (hA : NormalSplit P A e) : IntegralSpectra P A :=
  (omitsDisks_iff_spectra R hA.fitted.logarithmicEnds (analytic_image hA)).mp (h.omits (defaultMark P))

def Realized (V : Variation (AffineLine.model P) r) : Prop :=
  Geometric V ∨ ∃ (z : AffineLine.Space P) (D : V.MonodromySplit (AffineLine.smooth P) z),
    Geometric D.moving.variation

theorem Realized.omits (h : Realized V) (x : punctured P) : OmitsDisks V x := by
  rcases h with h | ⟨z,D,h⟩
  · exact h.omits x
  exact (EllipticMotion.omits_iff_moving D).mpr (h.omits x)

open RealSites RealSites.PoleData Fuchsian.SpinSquare.Permuted

/-- A sufficient geometric assertion on the existing countable
list of primitive cases. Existence of these presentations is open. -/
def GeometricTest : Prop :=
  ∀ a : AllCases, a.2.2.val.1.val = 6 ∨ 8 ≤ a.2.2.val.1.val →
    Residual (select a.2.2).V (defaultMark (select a.2.2).P) → Realized (select a.2.2).V

theorem integral_of_geometric (h : GeometricTest) : IntegralConjugateTraces := by
  apply PoleData.integral_iff_residualCertificates.mpr
  intro a hr ha
  exact (equation _).certificate_iff.mpr ((SeparatedSpectrum.hasRealSamples_iff
    (defaultMark_algebraic _)).mpr ((h a hr ha).omits _))

theorem analyticZilberPink_iff_rational_of_geometric (h : GeometricTest) :
    AnalyticZilberPink ↔ RationalPointTest :=
  analyticZilberPink_iff_rational_of_integral_traces (integral_of_geometric h)

end
end ZilberPink.Fuchsian.Infinitesimal.TraceEvidence
