import ZilberPink.SeparatedSpectrumSites
import ZilberPink.TangentMotionCriterion

/-!
# Testing the polynomial correction at separated bare coefficients
-/

namespace ZilberPink.ScottMotion.SeparatedSpectrum

open Set Function Filter Matrix Coordinates PathCover Fuchsian Fuchsian.Infinitesimal
open Equations Equations.Filtered PlaneVariation ConjugateReturn AffineLine
open Energy.Characters LogDegree ArithmeticKernel FrameTuple FreeCoordinates GaugeFamily
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r h l : ℕ} {P Q : Finset ℂ} {x : punctured P}
    {V : Variation (model P) r} {A : ℂ → Mat r}
    {d : Fin r → ℤ} {W : Slots d l → Ring h} {s : Fin l → Fin h} {u : Vec h}

open TubeModel Separation

private theorem slot_injective (d : Fin r → ℤ) (l : ℕ) : Injective (Filtered.slot d l) := by
  intro i j he
  apply (Fintype.equivFin (BareIndex d l)).symm.injective
  unfold Filtered.slot at he
  generalize (Fintype.equivFin (BareIndex d l)).symm i = a at he ⊢
  generalize (Fintype.equivFin (BareIndex d l)).symm j = b at he ⊢
  cases a <;> cases b <;> simp_all

def SeparatedEquation (w : Equations.Space d l) : Prop :=
  SeparatedOn (parameterClosure (coefficientTuple w)) (coefficientTuple w)

theorem Eligible.bare {b : ℕ} {a : Vec (size d l b 0)} (he : Eligible V x d l b a) :
    SeparatedEquation (basis (primary d l b 0) a) := by
  let π := fun i : Slots d l => Fintype.equivFin (Packet d l (count r b 0)) (.inl i)
  have hp : Injective π := (Fintype.equivFin _).injective.comp Sum.inl_injective
  unfold SeparatedEquation
  rw [basis_primary]
  exact he.separated.coordinates (hp.comp (slot_injective d l))

/-- Only denominator and numerator coordinates occur in the
arithmetic tangent and its separation requirement. -/
def TangentTest : Prop :=
  ∀ (P : Finset ℂ), 0 ∈ P → 1 ∈ P → ¬ RankBound P 1 →
    ∀ (u : Vec P.card), Injective u → Finset.univ.image u = P →
    SeparatedOn (parameterClosure u) u →
    ∀ (r : ℕ) (V : Variation (model P) r) (x : punctured P),
    IsAlgebraic ℚ x.val → V.weight = 0 → V.FullMonodromyLie (smooth P) (ClosedFamily.mark x) →
    V.monodromyDimension (ClosedFamily.mark x) = r →
    ∀ (d : Fin r → ℤ) (w : Equations.Space d P.card), SeparatedEquation w →
    Nonempty (Realization V (fun t => system d P.card (w,t))) →
    scalarPart w = polePolynomial P → NormalSplit P (fun t => system d P.card (w,t)) d → SolvableTangents P w

theorem TangentTest.test (ht : TangentTest) : Test := by
  intro P r V x d l b a he
  have hc : l = P.card := by
    have h := congrArg Finset.card he.poles
    rwa [Finset.card_image_of_injective _ he.distinct,Finset.card_univ,Fintype.card_fin] at h
  subst l
  let w := basis (primary d P.card b 0) a
  have hs := ht P he.zero_mem he.one_mem he.rank _ he.distinct he.poles he.ordered
    r V x he.ordinary he.weight he.full he.dimension d w he.bare he.realized he.denominator he.normal
  exact (integralSpectra_iff_solvable (w:=w) he.realized.some he.denominator he.normal).mpr hs

theorem integral_iff_tangent : IntegralConjugateTraces ↔ AlgebraicIsolatedPoles ∧ TangentTest := by
  constructor
  · intro h
    refine ⟨(traceTest_iff_integral.mpr h).isolatedPoles,?_⟩
    intro P _ _ _ _ _ _ _ r V _ _ _ _ _ d w _ hR hD hn
    exact infinitesimalTest_iff_integral.mpr h P r d w V hR hD hn
  exact fun ⟨hi,ht⟩ => integral_iff_separated.mpr ⟨hi,ht.test⟩

end
end ZilberPink.ScottMotion.SeparatedSpectrum
