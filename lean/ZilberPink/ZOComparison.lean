import ZilberPink.ZOInclusion
import ZilberPink.ZOTest

/-!
# The ordinary Lie comparison on the arithmetic frame graph

At any chart center with low comparison, the full generic Lie
algebra of its arithmetic base locus lies in the image of
the tangent space of the ordinary tuple under the differential
of the relative marking. No arithmetic condition on the
periods or the coordinates of the center is required.
-/

namespace ZilberPink.Coordinates.Variation.ArithmeticPatch

open Filter Specialization
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
    {n r d : ℕ} {M : ProjectiveModel X n} {V : Variation M r} {x : X}
    {L : M.ImmersedPlot (whole X) x d} (D : V.ArithmeticPatch L)
    {w : Vec n} {Y : Subvariety X}

def OrdinaryLieAt (w : Vec n) (Y : Subvariety X) : Prop :=
  lie (V.germGroup Y D.i (L.g (L.q w))) ⊆
    ((relationTangent (D.lift w)).map (derivativeAt D.marking (D.lift w)) : Set (Mat r))

theorem ordinaryLieAt_of_low (hM : M.StableOverAlgebraics)
    (h : D.Shift (L.q w)) (hq : AnalyticAt ℂ L.q w)
    (hsp : ∀ᶠ v in 𝓝 w, Specialization.Specializes w v → M.chart L.j (L.g (L.q v)) = v)
    (he : M.arithmeticClosure {L.g (L.q w)} = (Y : Set X))
    (hb : V.MarkedDescentInput Y D.i (L.g (L.q w))) (hl : D.LowComparisonAt w) :
    D.OrdinaryLieAt w Y := by
  let b := D.frameChart h hq
  have hc : b.base 0 = L.g (L.q w) := congrArg L.g (add_zero _)
  have he' : M.arithmeticClosure {b.base 0} = (Y : Set X) := hc.symm ▸ he
  have hw : M.chart L.j (b.base 0) = w := hc.symm ▸ hsp.self_of_nhds (fun _ h => h)
  obtain ⟨s,C,hC⟩ := exists_regular_chart (D.lift w)
  have hp := D.regularProjection h hq C hsp
  let q := b.restrict C hp he'
  obtain ⟨H⟩ := D.comparison h hq C hC hp
  have hform := (q.relationsPersist_of_deRham hC H).2
  have hr := (D.hasLowRepresentative h hq hw hl).closure hM C hp he'
  have hb' : V.MarkedDescentInput Y D.i (b.base 0) := hc.symm ▸ hb
  have hi := q.germ_inclusion_of_representatives hM he' hform hb' hr
  have ht : (tangentMap q.Ψ).range =
      (relationTangent (D.lift w)).map (derivativeAt D.marking (D.lift w)) := by
    rw [show q = b.restrict C hp he' from rfl,FrameChart.tangent_restrict,
      show b.θ = D.marking from D.marking_eq h hq]
  intro T hT
  rw [← ht]
  exact rationalCore_le _ (hi (show T ∈ lie (V.germGroup Y D.i (b.base 0)) from hc.symm ▸ hT))

theorem comparisonRank_of_ordinaryLieAt (hs : M.Smooth) (hM : M.StableOverAlgebraics)
    (hi : L.g (L.q w) ∈ V.patch D.i) (he : M.arithmeticClosure {L.g (L.q w)} = (Y : Set X))
    (hl : D.OrdinaryLieAt w Y) : V.data.a Y ≤ D.comparisonRank w := by
  obtain ⟨d,hP⟩ := hM.localPlot_arithmeticClosure (L.g (L.q w))
  rw [he] at hP
  obtain ⟨P⟩ := hP
  obtain ⟨y,_,hy,hG,_,_,_,hr⟩ := V.germGroup_maximal hs P hi
  have hle : V.chartLieSpace hy ≤ (relationTangent (D.lift w)).map (derivativeAt D.marking (D.lift w)) :=
    fun T hT => hl (hG.symm ▸ (show T ∈ lie (V.markedGroup D.i y) from hT))
  exact hr.symm.le.trans (Filtered.rank_mono _ hle)

theorem eventually_ordinaryLieAt_of_low (hM : M.StableOverAlgebraics) :
    ∀ᶠ w in 𝓝 (M.chart L.j x), M.chart L.j (L.g (L.q w)) = w →
      ∀ (Y : Subvariety X), M.arithmeticClosure {L.g (L.q w)} = (Y : Set X) →
        V.MarkedDescentInput Y D.i (L.g (L.q w)) → D.LowComparisonAt w → D.OrdinaryLieAt w Y := by
  have ht : Tendsto L.q (𝓝 (M.chart L.j x)) (𝓝 0) := by
    simpa only [L.origin] using L.analytic.continuousAt.tendsto
  filter_upwards [ht.eventually D.eventually_shift,L.analytic.eventually_analyticAt,L.recover_specializes hM]
    with w h hq hsp hw Y he hb hl
  have hj : M.rep (L.g (L.q w)) L.j ≠ 0 := by simpa only [add_zero] using h.chart.self_of_nhds
  have hm : w ∈ M.affinePiece L.j (whole X) := ⟨_,Set.mem_univ _,hj,hw⟩
  exact D.ordinaryLieAt_of_low hM h hq (hsp.mono fun _ h ha => h ha hm) he hb hl

theorem ordinaryLieAt_center (hM : M.StableOverAlgebraics)
    (he : M.arithmeticClosure {x} = (Y : Set X)) (hb : V.MarkedDescentInput Y D.i x)
    (hl : D.LowComparisonAt (M.chart L.j x)) : D.OrdinaryLieAt (M.chart L.j x) Y := by
  have h := (D.eventually_ordinaryLieAt_of_low hM).self_of_nhds
  rw [L.origin,L.center] at h
  exact h rfl Y he hb hl

theorem hasComparisonRank_of_low (hs : M.Smooth) (hM : M.StableOverAlgebraics)
    {Z : Subvariety X} (hb : V.ClosedTensorOrbits ∨ sdim (hM.envelope Z) ≤ 1)
    (hl : D.HasLowComparisons hM Z) : D.HasComparisonRank hM Z := by
  have ht : Tendsto L.q (𝓝 (M.chart L.j x)) (𝓝 0) := by
    simpa only [L.origin] using L.analytic.continuousAt.tendsto
  filter_upwards [D.eventually_ordinaryLieAt_of_low hM,ht.eventually D.eventually_shift,hl]
    with w h hi hl hz hw he
  exact D.comparisonRank_of_ordinaryLieAt hs hM hi.mem he
    (h hw _ he (V.markedDescentInput_of_orbits_or_curve hM he hi.mem hb) (hl hz hw he))

end
end ZilberPink.Coordinates.Variation.ArithmeticPatch
