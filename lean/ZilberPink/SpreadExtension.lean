import ZilberPink.SpreadCompletion
import ZilberPink.AZCriterion
import ZilberPink.MovingTraceOrbit

/-!
# Extension of the moving loop representation in a faithful spread

Finite orbit is for conjugation by the classical total group.
An extension may use a finite-index subgroup containing the
fiber. In the completed case this subgroup must be open.
-/

namespace ZilberPink.Coordinates.FaithfulSpread

open Set Trace Arithmetic

variable {A : ModelObj} {z : A.X} (D : FaithfulSpread A z) {r : ℕ} {V : Variation A.M r}
    (E : V.MonodromySplit A.smooth z)

theorem finite_iff_complex (V : Variation A.M r) :
    D.FiniteTraceOrbit V ↔ (traceOrbit D.splitExact.conjugation (matrixTrace (V.piMatrices (A.M.point z)))).Finite := by
  apply finite_orbit_of_cast D.splitExact.conjugation (algebraMap ℚ ℂ).injective
  intro a
  change algebraMap ℚ ℂ ((V.integerPiMatrices z a).map (Int.castRingHom ℚ)).trace =
    (V.piMatrices (A.M.point z) a).trace
  rw [← V.integerPiMatrices_cast,← AddMonoidHom.map_trace,← AddMonoidHom.map_trace]
  exact map_intCast (algebraMap ℚ ℂ) _

theorem finite_moving (h : D.FiniteTraceOrbit V) : D.FiniteTraceOrbit E.moving.variation :=
  (D.finite_iff_complex _).mpr (E.finite_moving_orbit D.splitExact.conjugation ((D.finite_iff_complex V).mp h))

def HasRationalExtension : Prop :=
  let σ := D.rational E.moving.variation
  ∃ H : Subgroup D.total, D.geometric ≤ H ∧ H.FiniteIndex ∧
    ∃ L : E.AdjointExtension (insideRep σ H), (∀ K : E.AdjointExtension (insideRep σ H), K = L) ∧
      (∀ g, InClosure ℚ (range σ) (L.matrixAction g)) ∧
      ∃ P : Submodule ℤ (Fin E.s → ℚ), P.FG ∧ Submodule.span ℚ (P : Set (Fin E.s → ℚ)) = ⊤ ∧
        ∀ g x, x ∈ P → L.action g x ∈ P

def HasDyadicExtension : Prop :=
  let σ := D.dyadicRep E.moving.variation
  ∃ H : Subgroup (Completion D.total), D.completedGeometric ≤ H ∧ H.FiniteIndex ∧
    IsOpen (H : Set (Completion D.total)) ∧
    ∃ L : E.AdjointExtension (insideRep σ H), (∀ K : E.AdjointExtension (insideRep σ H), K = L) ∧
      (∀ x, Continuous (fun g => L.action g x)) ∧
      (∀ g, InClosure ℚ_[2] (range σ) (L.matrixAction g)) ∧
      ∃ P : Submodule ℤ_[2] (Fin E.s → ℚ_[2]), P.FG ∧ Submodule.span ℚ_[2] (P : Set (Fin E.s → ℚ_[2])) = ⊤ ∧
        ∀ g x, x ∈ P → L.action g x ∈ P

theorem finite_iff_rational_extension : D.FiniteTraceOrbit E.moving.variation ↔ D.HasRationalExtension E := by
  let V := E.moving.variation
  obtain ⟨R,hR⟩ := V.exists_integral_monodromy_matrices z
  have he := (D.range_rational V).trans (V.integerPi_cast_range z ℚ R hR)
  exact (D.finite_iff_rational V).trans (E.rational_orbit_iff_geometric R hR (D.rational V) he)

theorem finite_iff_dyadic_extension : D.FiniteTraceOrbit E.moving.variation ↔ D.HasDyadicExtension E := by
  let V := E.moving.variation
  obtain ⟨R,hR⟩ := V.exists_integral_monodromy_matrices z
  have he := (D.range_dyadicRep V).trans (congrArg closure (V.integerPi_cast_range z ℚ_[2] R hR))
  exact (D.finite_iff_dyadic V).trans
    (E.padic_orbit_iff_geometric R hR (D.dyadicRep V) (D.continuous_dyadicRep V)
      (subset_closure.trans he.symm.subset) he.subset)

theorem rational_iff_dyadic_extension : D.HasRationalExtension E ↔ D.HasDyadicExtension E :=
  (D.finite_iff_rational_extension E).symm.trans (D.finite_iff_dyadic_extension E)

theorem extensions_of_finite_orbit (h : D.FiniteTraceOrbit V) :
    D.HasRationalExtension E ∧ D.HasDyadicExtension E :=
  ⟨(D.finite_iff_rational_extension E).mp (D.finite_moving E h),
    (D.finite_iff_dyadic_extension E).mp (D.finite_moving E h)⟩

end ZilberPink.Coordinates.FaithfulSpread
