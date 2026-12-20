import ZilberPink.TubeInductionInclusion
import ZilberPink.MatchingLieTests
import ZilberPink.RationalPointReduction

/-!
# Arithmetic realization from horizontal flags on a tube

The comparison takes place on the original punctured
plane, with the identity as its covering map.
-/

namespace ZilberPink.Energy.Characters.Family.VerticalLift

open Function Set Coordinates PathCover TubeModel
noncomputable section

variable {T : ModelObj} {ht : T.M.StableOverAlgebraics} {q r : ℕ} {v : Fin q → RelativeLine.Site ht}
    {F : Family T.M.Points q} {x : T.M.Points} {V : Variation (AffineLine.model (F.X x).P) r}
    {J : V.MonodromySplit (AffineLine.smooth _) (ClosedFamily.mark (F.X x).w)}
    (L : F.VerticalLift x V J) (h : Presents v F)

theorem exists_realization (hf : L.HasFlags h) :
    ∃ R : V.MovingLoopRealization (AffineLine.smooth _),
      R.C = ClosedFamily.plane (F.X x).P ∧ R.B = obj v ∧ R.W.r = L.H.index * J.s := by
  let B := ClosedFamily.plane (F.X x).P
  let z := ClosedFamily.mark (F.X x).w
  obtain ⟨W,A,hr,hi,hA⟩ := L.exists_inclusion h hf
  have hc : IsCoveringMap B.M.regular_id.onPoints := by
    apply PathCover.covering_clopen
    · exact Topology.IsEmbedding.id
    change IsClopen (range id)
    rw [range_id]
    exact isClopen_univ
  have hd (γ : Path (B.M.point z) (B.M.point z)) :
      ((W.V.pullback (h.fiber_regular x)).transportChange γ).l * A =
        A * ((J.moving.variation.pullback B.M.regular_id).transportChange γ).l := by
    let g := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)
    change (W.V.pullback (h.fiber_regular x)).piMatrices _ g * A =
      A * (J.moving.variation.pullback B.M.regular_id).piMatrices _ g
    rw [J.moving.variation.piMatrices_pullback B.M.regular_id]
    exact hA g
  obtain ⟨K,hK⟩ := (W.V.pullback (h.fiber_regular x)).exists_loopMap_of_injective
    (J.moving.variation.pullback B.M.regular_id) z A hi hd
  let R : V.MovingLoopRealization (AffineLine.smooth _) :=
    ⟨B,id,B.M.regular_id,hc,Function.surjective_id,fun y => finite_singleton y,z,J,
      obj v,stable v,W,h.fiber x,h.fiber_regular x,K,hK⟩
  exact ⟨R,rfl,rfl,hr⟩

theorem finiteOptima (hf : L.HasFlags h) (ha : RationalPointTest) : V.FiniteOptima := by
  obtain ⟨R,_⟩ := L.exists_realization h hf
  exact R.finiteOptima (ha.whole.joint R.B R.stable R.W)

theorem arithmeticFullMatches (hf : L.HasFlags h) (hw : V.weight = 0)
    {z : AffineLine.Space (F.X x).P} (hz : V.FullMonodromyLie (AffineLine.smooth _) z) :
    WeightedVariation.arithmeticFullMatches (A:=ClosedFamily.plane (F.X x).P) ⟨r,V,hw⟩ = univ := by
  obtain ⟨R,_⟩ := L.exists_realization h hf
  exact WeightedVariation.arithmeticFullMatches_of_loopRealization
    (A:=ClosedFamily.plane (F.X x).P) ⟨r,V,hw⟩ hz R

end
end ZilberPink.Energy.Characters.Family.VerticalLift
