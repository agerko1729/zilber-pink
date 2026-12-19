import ZilberPink.ZOPatch
import ZilberPink.ZORankPatch
import ZilberPink.ZOTangent

/-!
# Computing the rank test at the original tuple

Take the differentials of algebraic-coefficient polynomial
relations at the marked tuple. Map their common kernel by the
marking differential and project modulo the flag stabilizer.
The dimension is independent of the choice of arithmetic chart.
-/

namespace ZilberPink.Coordinates.Variation

open Specialization Filter
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
    {n r s m d : ℕ} {M : ProjectiveModel X n} {V : Variation M r} {x : X}
    {Y : Subvariety X} {p : Vec m} (F : V.FrameChart p) (C : Chart p d)
    (hp : F.RegularProjection C) (he : M.arithmeticClosure {F.base 0} = (Y : Set X))

omit [IrreducibleSpace X] in
theorem FrameChart.tangent_restrict :
    (tangentMap (F.restrict C hp he).Ψ).range = (relationTangent p).map (derivativeAt F.θ p) := by
  have ht : tangentMap (F.restrict C hp he).Ψ = (derivativeAt F.θ p).comp (fderiv ℂ C.g 0).toLinearMap := by
    apply LinearMap.ext
    intro v
    change derivativeAt (F.θ ∘ C.g) 0 v = derivativeAt F.θ p (fderiv ℂ C.g 0 v)
    rw [derivativeAt_comp (c := F.θ) (fun i j => C.center.symm ▸ (F.marking i j).differentiableAt)
      C.analytic.differentiableAt,C.center]
  rw [ht,← C.tangent_range]
  exact LinearMap.range_comp _ _

namespace ArithmeticPatch

variable {L : M.ImmersedPlot (whole X) x s} (D : V.ArithmeticPatch L)

def comparisonRank (w : Vec n) : ℤ :=
  Filtered.rank (parabolicSpace V.label (V.H D.i (L.g (L.q w))))
    ((relationTangent (D.lift w)).map (derivativeAt D.marking (D.lift w)))

theorem markingRank_eq {w : Vec n} (h : D.Shift (L.q w)) (hq : AnalyticAt ℂ L.q w)
    (C : Chart (D.lift w) d) (hp : (D.frameChart h hq).RegularProjection C)
    (he : M.arithmeticClosure {(D.frameChart h hq).base 0} = (Y : Set X)) :
    ((D.frameChart h hq).restrict C hp he).markingRank = D.comparisonRank w := by
  unfold MarkedGraph.markingRank
  rw [FrameChart.tangent_restrict,D.marking_eq h hq]
  change Filtered.rank (parabolicSpace V.label (V.H D.i (L.g (L.q w + 0)))) _ = _
  rw [add_zero]
  rfl

def HasComparisonRank (hM : M.StableOverAlgebraics) (Z : Subvariety X) : Prop :=
  ∀ᶠ w in 𝓝 (M.chart L.j x), L.g (L.q w) ∈ (Z : Set X) → M.chart L.j (L.g (L.q w)) = w →
    M.arithmeticClosure {L.g (L.q w)} = (hM.envelope Z : Set X) →
      V.data.a (hM.envelope Z) ≤ D.comparisonRank w

theorem hasMarkingRank_of_comparisonRank {hM : M.StableOverAlgebraics} {Z : Subvariety X}
    (h : D.HasComparisonRank hM Z) : D.HasMarkingRank hM Z := by
  filter_upwards [h] with w hw h hq b hz hc _ he d C hp _
  have heq : b.base 0 = L.g (L.q w) := congrArg L.g (add_zero _)
  rw [D.markingRank_eq h hq C hp he]
  exact hw (heq ▸ hz) (heq ▸ hc) (heq ▸ he)

end ArithmeticPatch

theorem optimum_defined_of_comparisonRank (hM : M.StableOverAlgebraics)
    {A : Set X} (hA : Chow.DefinedOverAlgebraics M.chow A) {Z : Subvariety X}
    (hz : Z ∈ optima V.data.e (inside A)) {E : Set X} (hE : IsClosed E) (hZ : ¬ (Z : Set X) ⊆ E)
    (hD : ∀ x ∈ (Z : Set X), x ∉ E → ∃ (s : ℕ) (L : M.ImmersedPlot (whole X) x s)
      (D : V.ArithmeticPatch L), D.HasComparisonRank hM Z) :
    Chow.DefinedOverAlgebraics M.chow (Z : Set X) := by
  apply optimum_defined_of_markingRank hM Z hA hz hE hZ
  intro x hx hn
  obtain ⟨s,L,D,hd⟩ := hD x hx hn
  exact ⟨s,L,D,D.hasMarkingRank_of_comparisonRank hd⟩

end
end ZilberPink.Coordinates.Variation
