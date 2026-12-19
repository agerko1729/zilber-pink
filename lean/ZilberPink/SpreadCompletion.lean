import ZilberPink.FaithfulSpread
import ZilberPink.SplitTraceOrbit
import ZilberPink.AAIPi
import ZilberPink.AACAlphabet

/-!
# Split exactness for completed spread fundamental groups

Completion here is profinite completion of the classical
topological fundamental group. The total group acts on
the fiber group by conjugation.
-/

namespace ZilberPink.Coordinates.FaithfulSpread

open Set Trace Arithmetic Function
noncomputable section

variable {A : ModelObj} {z : A.X} (D : FaithfulSpread A z)

abbrev total := D.S.M.Loops (D.i z)

abbrev geometric := D.toPointedSpread.baseLoops.ker

abbrev completedGeometric := (completedMap D.toPointedSpread.baseLoops).ker

theorem splitExact :
    SplitExact D.toPointedSpread.fiberLoops D.toPointedSpread.baseLoops D.toPointedSpread.sectionLoops :=
  ⟨D.faithful,D.exact_loops,D.toPointedSpread.split_loops⟩

theorem completed_exact :
    SplitExact (completedMap D.toPointedSpread.fiberLoops) (completedMap D.toPointedSpread.baseLoops)
      (completedMap D.toPointedSpread.sectionLoops) :=
  D.splitExact.completed (A.M.fundamental_fg A.smooth (A.M.point z))

variable {r : ℕ} (V : Variation A.M r)

def matrices (K : Type) [Field K] : A.M.Loops z →* Square K r :=
  (Int.castRingHom K).mapMatrix.toMonoidHom.comp (V.integerPiMatrices z)

def FiniteTraceOrbit : Prop := (traceOrbit D.splitExact.conjugation (matrixTrace (matrices (z := z) V ℚ))).Finite

def rational : D.geometric →* Square ℚ r :=
  (matrices V ℚ).comp D.splitExact.kernelEquiv.symm.toMonoidHom

def dyadicRep : D.completedGeometric →* Square ℚ_[2] r :=
  (V.dyadicPi z).comp D.completed_exact.kernelEquiv.symm.toMonoidHom

theorem continuous_dyadicRep : Continuous (D.dyadicRep V) :=
  (dyadic_continuous _).comp (D.completed_exact.continuous_inverse (completedMap_continuous _))

theorem finite_iff_rational :
    D.FiniteTraceOrbit V ↔ (traceOrbit (conj D.geometric) (matrixTrace (D.rational V))).Finite :=
  (D.splitExact.traceOrbit_kernel (matrixTrace (matrices V ℚ))).symm

theorem finite_iff_completed :
    D.FiniteTraceOrbit V ↔ (traceOrbit D.completed_exact.conjugation (matrixTrace (V.dyadicPi z))).Finite := by
  have hc : Continuous (matrixTrace (V.dyadicPi z)) :=
    continuous_finsetSum Finset.univ (fun i _ => (dyadic_continuous (V.integerPiMatrices z)).matrix_elem i i)
  refine (D.splitExact.finite_orbit_iff (A.M.fundamental_fg A.smooth (A.M.point z)) hc
    (f := algebraMap ℚ ℚ_[2]) (algebraMap ℚ ℚ_[2]).injective ?_).symm
  intro a
  change (dyadic (V.integerPiMatrices z) (eta _ a)).trace =
    algebraMap ℚ ℚ_[2] ((V.integerPiMatrices z a).map (Int.castRingHom ℚ)).trace
  rw [dyadic_eta,← AddMonoidHom.map_trace,← AddMonoidHom.map_trace]
  exact (map_intCast (algebraMap ℚ ℚ_[2]) _).symm

theorem finite_iff_dyadic :
    D.FiniteTraceOrbit V ↔ (traceOrbit (conj D.completedGeometric) (matrixTrace (D.dyadicRep V))).Finite :=
  (D.finite_iff_completed V).trans (D.completed_exact.traceOrbit_kernel (matrixTrace (V.dyadicPi z))).symm

theorem range_rational : range (D.rational V) = range (matrices (z := z) V ℚ) :=
  D.splitExact.kernelEquiv.symm.surjective.range_comp (matrices (z := z) V ℚ)

theorem range_dyadicRep : range (D.dyadicRep V) = closure (range (matrices (z := z) V ℚ_[2])) :=
  (D.completed_exact.kernelEquiv.symm.surjective.range_comp _).trans (range_dyadic _)

end
end ZilberPink.Coordinates.FaithfulSpread
