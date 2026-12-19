import ZilberPink.ABDDiagonal
import ZilberPink.ZOComparison

/-!
# The ordinary rank estimate from sequential displacement
-/

namespace ZilberPink.Coordinates.Variation.ArithmeticPatch

open Filter Specialization
open scoped Topology

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
    {n r d : ℕ} {M : ProjectiveModel X n} {V : Variation M r} {x : X}
    {L : M.ImmersedPlot (whole X) x d} (D : V.ArithmeticPatch L)
    (hs : M.Smooth) (hM : M.StableOverAlgebraics) {Z : Subvariety X}
    (hb : V.ClosedTensorOrbits ∨ sdim (hM.envelope Z) ≤ 1)

include hs hb

theorem hasComparisonRank_of_representatives (hr : D.HasRepresentatives hM Z) :
    D.HasComparisonRank hM Z := by
  have ht : Tendsto L.q (𝓝 (M.chart L.j x)) (𝓝 0) := L.origin ▸ L.analytic.continuousAt.tendsto
  filter_upwards [ht.eventually D.eventually_shift,L.analytic.eventually_analyticAt,L.recover_specializes hM,hr]
    with w h hq hsp hr hz hw he
  apply D.comparisonRank_of_ordinaryLieAt hs hM h.mem he
  have hj : M.rep (L.g (L.q w)) L.j ≠ 0 := by simpa only [add_zero] using h.chart.self_of_nhds
  have hm : w ∈ M.affinePiece L.j (whole X) := ⟨_,Set.mem_univ _,hj,hw⟩
  let b := D.frameChart h hq
  have hc : b.base 0 = L.g (L.q w) := congrArg L.g (add_zero _)
  have he' : M.arithmeticClosure {b.base 0} = (hM.envelope Z : Set X) := hc.symm ▸ he
  obtain ⟨s,C,hC⟩ := exists_regular_chart (D.lift w)
  have hp := D.regularProjection h hq C (hsp.mono fun _ h ha => h ha hm)
  let q := b.restrict C hp he'
  obtain ⟨H⟩ := D.comparison h hq C hC hp
  have hrep := hr h hq (hc.symm ▸ hz) (hc.symm ▸ hw) he' s C hp hC
  have hgi := V.markedDescentInput_of_orbits_or_curve hM he' b.mem hb
  have hi := q.germ_inclusion_of_representatives hM he' (q.relationsPersist_of_deRham hC H).2 hgi hrep
  have ht : (tangentMap q.Ψ).range =
      (relationTangent (D.lift w)).map (derivativeAt D.marking (D.lift w)) := by
    rw [show q = b.restrict C hp he' from rfl,FrameChart.tangent_restrict,
      show b.θ = D.marking from D.marking_eq h hq]
  intro T hT
  rw [← ht]
  exact rationalCore_le _ (hi (show T ∈ lie (V.germGroup _ D.i (b.base 0)) from hc.symm ▸ hT))

theorem hasComparisonRank_of_sequential (hD : D.SequentialDisplacement) : D.HasComparisonRank hM Z :=
  D.hasComparisonRank_of_representatives hs hM hb (D.hasRepresentatives_of_sequential hM Z hD)

end ZilberPink.Coordinates.Variation.ArithmeticPatch
