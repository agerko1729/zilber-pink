import ZilberPink.CompatibleFlag
import ZilberPink.GraphDifferential
import ZilberPink.GraphTangents
import ZilberPink.ProjectionDimension
import ZilberPink.Comparison

/-!
# The rank comparison on a marked graph germ

We retain the local period frame, the holomorphic projection from
a smooth germ and the moving change of frame. We require lifts
of Lie algebra directions, corrected graph directions, and the
flag part of the upper bound. Their existence is a hypothesis.
The base part of the upper bound follows from the source dimension.
-/

namespace ZilberPink.Coordinates.Variation

open Filter Module
open scoped Topology

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
variable {n r : ℕ} {M : ProjectiveModel X n} (V : Variation M r)

/-- Local data at an ordinary comparison point over Y. -/
structure MarkedGraph (Y : Subvariety X) where
  s : ℕ
  t : ℕ
  base : Vec s → X
  j : Fin n
  chart : ∀ᶠ v in 𝓝 0, M.rep (base v) j ≠ 0
  analytic : AnalyticAt ℂ (M.chart j ∘ base) 0
  immersed : Function.Injective (fderiv ℂ (M.chart j ∘ base) 0)
  i : X
  mem : base 0 ∈ V.patch i
  S : Vec s → Mat r
  frame : HorizontalFrame V.label (V.H i ∘ base) S
  p : Vec t → Vec s
  center : p 0 = 0
  holomorphic : AnalyticAt ℂ p 0
  lands : ∀ᶠ v in 𝓝 0, base (p v) ∈ (Y : Set X)
  Ψ : Vec t → Mat r
  identity : Ψ 0 = 1
  marking : ∀ l m, AnalyticAt ℂ (fun v => Ψ v l m) 0

namespace MarkedGraph

variable {V} {Y : Subvariety X} (q : V.MarkedGraph Y)

/-- Lift the generic Lie algebra directions of Y modulo the stabilizer. -/
def Lifts : Prop :=
  ∃ y ∈ (Y : Set X), ∃ hy : y ∈ V.patch q.i,
    let F := parabolicSpace V.label (V.H q.i (q.base 0))
    V.markedGroup q.i (q.base 0) ⊆ V.markedGroup q.i y ∧
    Filtered.rank F (V.chartLieSpace hy) = V.data.a Y ∧
      ∀ T ∈ V.chartLieSpace hy, ∃ v, T - tangent q.Ψ v ∈ F

/-- Distinct source directions remain independent after correction. -/
def Directions (k : ℕ) : Prop :=
  ∃ c : Fin k → Vec q.t, LinearIndependent ℂ (fun i => fderiv ℂ q.p 0 (c i)) ∧
    ∀ l, tangent q.Ψ (c l) ∈ parabolicSpace V.label (V.H q.i (q.base 0))

/-- Upper bound for the rank of the flag component. -/
def FlagBound (Z : Subvariety X) : Prop :=
  Filtered.rank (parabolicSpace V.label (V.H q.i (q.base 0)))
    (frameDerivative (fun v => (q.Ψ v)⁻¹ * q.S (q.p v))).range ≤ V.data.a Z

end MarkedGraph

/-- Sufficient local data for one comparison. The center is
allowed to lie outside Z. -/
structure ComparisonGerm (Z Y : Subvariety X) extends V.MarkedGraph Y where
  lifts : toMarkedGraph.Lifts
  directions : toMarkedGraph.Directions (Order.height Z).toNat
  flag : toMarkedGraph.FlagBound Z

theorem ComparisonGerm.rank {Z Y : Subvariety X} (q : V.ComparisonGerm Z Y)
    (hfin : Order.height (whole X) < ⊤) : RankEstimate V.data.a sdim Z Y := by
  let F := parabolicSpace V.label (V.H q.i (q.base 0))
  let D := frameDerivative q.S
  let p := (fderiv ℂ q.p 0).toLinearMap
  let f := tangentMap q.Ψ
  let W := (p.prod f).range
  let E := frameDerivative (fun v => (q.Ψ v)⁻¹ * q.S (q.p v))
  have he : E = D.comp p - f := frameDerivative_moving_comp q.frame.analytic
    q.frame.flags.self_of_nhds.1 q.marking q.identity q.holomorphic q.center
  have hm : W.map (GraphTangent.project F D) ≤ p.range.prod (E.range.map F.mkQ) := by
    rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
    change (p v, F.mkQ (D (p v) - f v)) ∈ p.range.prod (E.range.map F.mkQ)
    have hv : D (p v) - f v = E v := by rw [he]; rfl
    rw [hv]
    exact ⟨⟨v, rfl⟩, E v, ⟨v, rfl⟩, rfl⟩
  have hupper := GraphTangent.upper_bound F D W E.range p.range hm
  have hdim : (finrank ℂ p.range : ℤ) ≤ sdim Y :=
    M.projection_rank_le hfin q.holomorphic q.center q.chart q.analytic q.immersed q.lands
  have hflag : Filtered.rank F E.range ≤ V.data.a Z := q.flag
  obtain ⟨_, _, hy, _, hY, hΩ⟩ := q.lifts
  have hdir : ∃ c : Fin (Order.height Z).toNat → Vec q.s, LinearIndependent ℂ c ∧
      ∀ i, ∃ T ∈ F, (c i, T) ∈ W := by
    obtain ⟨c, hc, hc'⟩ := q.directions
    exact ⟨fun i => p (c i), hc, fun i => ⟨f (c i), hc' i, c i, rfl⟩⟩
  have hlift : ∀ T ∈ V.chartLieSpace hy, ∃ v U, (v, U) ∈ W ∧ T - U ∈ F := by
    intro T hT
    obtain ⟨v, hv⟩ := hΩ T hT
    exact ⟨p v, f v, ⟨v, rfl⟩, hv⟩
  have hlower := GraphTangent.lower_bound F D W (V.chartLieSpace hy) hlift hdir
  rw [show Filtered.rank F (V.chartLieSpace hy) = V.data.a Y from hY] at hlower
  exact hlower.trans (hupper.trans (add_le_add hdim hflag))

end ZilberPink.Coordinates.Variation
