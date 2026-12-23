import ZilberPink.ZOPatch
import ZilberPink.ZORank
import ZilberPink.PatchComparison
import ZilberPink.ZOTangent

/-!
# Computing the rank test at the original tuple

Take the differentials of algebraic-coefficient polynomial
relations at the marked tuple. Map their common kernel by the
marking differential and project modulo the flag stabilizer.
The dimension is independent of the choice of arithmetic chart.
-/

/-!
## Ordinary descent from a single rank test on a patch

A lower bound on the rank of the marking modulo the flag
stabilizer can replace both nearby representatives and the
algebraicity condition on tensor loci.
-/

namespace ZilberPink.Coordinates.Variation

open Filter
open scoped Topology

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
    {n r s : ℕ} {M : ProjectiveModel X n} {V : Variation M r} {x : X}
    {L : M.ImmersedPlot (whole X) x s} (hM : M.StableOverAlgebraics)
    (Z : Subvariety X)

namespace ArithmeticPatch

variable (D : V.ArithmeticPatch L)

/-- Only centers of the source that are generic in the envelope
and admit an immersed source lift need this test. -/
def HasMarkingRank : Prop :=
  ∀ᶠ w in 𝓝 (M.chart L.j x), ∀ (h : D.Shift (L.q w)) (hq : AnalyticAt ℂ L.q w),
    let b := D.frameChart h hq
    b.base 0 ∈ (Z : Set X) → M.chart L.j (b.base 0) = w → Nonempty (b.Source Z) →
    ∀ (he : M.arithmeticClosure {b.base 0} = (hM.envelope Z : Set X))
      (d : ℕ) (C : Specialization.Chart (D.lift w) d) (hp : b.RegularProjection C),
      C.Regular → V.data.a (hM.envelope Z) ≤ (b.restrict C hp he).markingRank

theorem rankEstimate_of_markingRank (T : M.ImmersedPlot Z x (Order.height Z).toNat)
    (hr : D.HasMarkingRank hM Z) : RankEstimate V.data.a sdim Z (hM.envelope Z) := by
  let w := coords (L := L) T
  have hj : M.rep (T.g 0) L.j ≠ 0 := by
    rw [T.center]
    simpa only [L.center] using L.chart.self_of_nhds
  have hw : Tendsto w (𝓝 0) (𝓝 (M.chart L.j x)) := by
    simpa only [Function.comp_apply,T.center] using (T.plot.analytic_chart hj).continuousAt.tendsto
  obtain ⟨u,⟨h,hq,hb,he,⟨a⟩,hp⟩,hu,hru⟩ :=
    ((D.frequently_source T hM).and_eventually (T.lands.and (hw.eventually hr))).exists
  let b := D.frameChart h hq
  obtain ⟨d,C,hC⟩ := Specialization.exists_regular_chart (D.lift (w u))
  have hy : b.base 0 ∈ (Z : Set X) := hb.symm ▸ hu
  have hby : M.chart L.j (b.base 0) = w u := congrArg (M.chart L.j) hb
  let q := b.restrict C (hp d C) he
  have hr' := hru h hq hy hby ⟨a⟩ he d C (hp d C) hC
  obtain ⟨H⟩ := D.comparison h hq C hC (hp d C)
  have hf := (q.relationsPersist_of_deRham hC H).1
  obtain ⟨_,ha,h₀,hid,_,hi⟩ := b.source_lift C a
  exact q.rankEstimate_of_markingRank (q.directions_of_graph ha h₀ hid hi) (q.flagBound_of_generic hy hf) hr'

end ArithmeticPatch

theorem optimum_defined_of_markingRank {A : Set X}
    (hA : Chow.DefinedOverAlgebraics M.chow A) (hz : Z ∈ optima V.data.e (inside A))
    {E : Set X} (hE : IsClosed E) (hZ : ¬ (Z : Set X) ⊆ E)
    (hD : ∀ x ∈ (Z : Set X), x ∉ E → ∃ (s : ℕ) (L : M.ImmersedPlot (whole X) x s)
      (D : V.ArithmeticPatch L), D.HasMarkingRank hM Z) :
    Chow.DefinedOverAlgebraics M.chow (Z : Set X) := by
  obtain ⟨F,hF,hn,hi⟩ := M.generic_immersedPlot Z
  have hh : ¬ (Z : Set X) ⊆ E ∪ F := fun he =>
    ((isPreirreducible_iff_isClosed_union_isClosed.mp Z.isIrreducible.2) E F hE hF he).elim hZ hn
  obtain ⟨x,hx,he⟩ := Set.not_subset.mp hh
  obtain ⟨T⟩ := hi x hx fun hf => he (Or.inr hf)
  obtain ⟨_,_,D,hd⟩ := hD x hx fun he' => he (Or.inl he')
  have hr := D.rankEstimate_of_markingRank hM Z T hd
  exact (hM.envelope_eq_iff Z).mp
    (eq_of_rank_estimate hz (M.arithmeticClosure_minimal hA hz.1) (hM.le_envelope Z) hr).symm

end ZilberPink.Coordinates.Variation

/-! ## From comparison rank to marking rank -/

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
