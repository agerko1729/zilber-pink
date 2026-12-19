import ZilberPink.AtypicalLocusSpread
import ZilberPink.DenseInduction

/-!
# Reducing the atypical locus to induced systems

A horizontal extension on one spread and comparisons
on the ordinary powers of its induced representation
suffice in the remaining ranks. Higher-dimensional
period geometry is a separate premise.
-/

namespace ZilberPink.Coordinates

open Set Topology

theorem FaithfulSpread.MovingLift.exists_realization {B : ModelObj} {r : ℕ} {V : Variation B.M r}
    {z : B.X} {E : V.MonodromySplit B.smooth z} {D : FaithfulSpread B z}
    (L : D.MovingLift E) (F : CosetFrames L.H) (hf : L.HasFlags)
    (P : (A : ModelObj) → WeightedVariation A.M 0 → Prop)
    (hp : ∀ (W : Variation D.S.M (F.q * E.s)) (hw : W.weight = 0),
      W.integerPiMatrices (D.i z) = F.induce L.marking.σ → P D.S ⟨_,W,hw⟩) :
    ∃ R : V.MovingLoopRealization B.smooth, P R.B R.W := by
  obtain ⟨W,hw,he⟩ := L.exists_induced F hf
  obtain ⟨T,hi,h⟩ := L.induced_inclusion F
  let X := T.map (Int.castRingHom ℂ)
  have hc : IsCoveringMap B.M.regular_id.onPoints := by
    apply PathCover.covering_clopen
    · exact IsEmbedding.id
    change IsClopen (range id)
    rw [range_id]
    exact isClopen_univ
  have ht (γ : Path (B.M.point z) (B.M.point z)) :
      ((W.pullback D.regular_i).transportChange γ).l * X =
        X * ((E.moving.variation.pullback B.M.regular_id).transportChange γ).l := by
    let g := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)
    change (W.pullback D.regular_i).piMatrices (B.M.point z) g * X =
      X * (E.moving.variation.pullback B.M.regular_id).piMatrices (B.M.point z) g
    rw [W.piMatrices_pullback,E.moving.variation.piMatrices_pullback]
    change W.piMatrices (D.S.M.point (D.i z)) (D.toPointedSpread.fiberLoops g) * T.map (Int.castRingHom ℂ) =
      T.map (Int.castRingHom ℂ) * E.moving.variation.piMatrices (B.M.point z) g
    rw [← W.integerPiMatrices_cast,he,← E.moving.variation.integerPiMatrices_cast,← Matrix.map_mul,h,Matrix.map_mul]
  obtain ⟨J,hJ⟩ := (W.pullback D.regular_i).exists_loopMap_of_injective
    (E.moving.variation.pullback B.M.regular_id) z X hi ht
  let R : V.MovingLoopRealization B.smooth :=
    ⟨B,id,B.M.regular_id,hc,Function.surjective_id,fun x => finite_singleton x,z,E,D.S,D.stableS,
      ⟨_,W,hw⟩,D.i,D.regular_i,J,hJ⟩
  exact ⟨R,hp W hw he⟩

def InducedComparisons : Prop :=
  ∀ (B : ModelObj) (r : ℕ) (V : Variation B.M r),
    (∀ z, Nonempty (FaithfulSpread B z)) → 4 ≤ r → 2 ≤ V.data.a (whole B.X) →
    (∀ z, 4 ≤ V.monodromyDimension z) →
    ∃ (z : B.X) (D : FaithfulSpread B z) (E : V.MonodromySplit B.smooth z)
      (L : D.MovingLift E) (F : CosetFrames L.H), L.HasFlags ∧
        ∀ (W : Variation D.S.M (F.q * E.s)) (hw : W.weight = 0),
          W.integerPiMatrices (D.i z) = F.induce L.marking.σ → D.S.ComparedPowers ⟨_,W,hw⟩

theorem InducedComparisons.faithful (h : InducedComparisons) : FaithfulComparisons := by
  intro B r V hp hr ha hm
  obtain ⟨_,_,_,L,F,hf,hc⟩ := h B r V hp hr ha hm
  exact L.exists_realization F hf (fun S W => S.ComparedPowers W) hc

theorem atypicalLocus_of_induced_comparisons
    (hr : InducedComparisons) (hg : HigherPeriodGeometry) : AtypicalLocusConjecture :=
  atypicalLocus_of_faithful_comparisons hr.faithful hg

end ZilberPink.Coordinates
