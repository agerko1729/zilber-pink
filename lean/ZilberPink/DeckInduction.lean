import ZilberPink.InducedDeck
import ZilberPink.MTListSum

/-!
# Realizing an induced representation by a variation

In the identity coset the original rational representation
embeds after the same lattice change as in all other cosets.
-/

namespace ZilberPink.Coordinates.DeckFiltration

open Set Function Arithmetic DirectImage
noncomputable section

variable {A : ModelObj} {z : A.X} {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Square ℚ r}
    (D : DeckFiltration A z w a Q) {H : Subgroup (A.M.Loops z)} [H.FiniteIndex]
    {ρ : H →* Square ℚ r}

theorem exists_induced (h : D.RationalAction ρ) (L : IntegralRepresentation ρ) :
    ∃ (W : WeightedVariation A.M w) (T : Matrix (Fin W.r) (Fin r) ℂ), W.r = H.index * r ∧
      Injective T.mulVec ∧ ∀ g : H, W.V.piMatrices (A.M.point z) g.val * T = T * (ρ g).map (algebraMap ℚ ℂ) := by
  letI := A.M.pathConnected_points
  obtain ⟨S⟩ := PathCover.exists_deckSections (A.M.point z) (TraceBound.base_hasBasis A.smooth)
  obtain ⟨F⟩ := exists_cosetFrames H
  let K := (D.change L.e).induced F
  let V := K.variation (F.induce L.σ) (D.induced_action F h L) S
  let W : WeightedVariation A.M w := ⟨_,V,rfl⟩
  let T : Matrix (Fin (F.q*r)) (Fin r) ℂ := insertAt F.ref * L.e.l
  have hi : F.q = H.index := by
    change F.q = Nat.card (_ ⧸ H)
    rw [← Nat.card_congr F.coset,Nat.card_fin]
  refine ⟨W,T,congrArg (fun k => k*r) hi,?_,?_⟩
  · intro x y he
    change (insertAt F.ref * L.e.l).mulVec x = (insertAt F.ref * L.e.l).mulVec y at he
    rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec] at he
    have hj := congrArg L.e.v.mulVec (insertAt_injective F.ref he)
    simpa only [Matrix.mulVec_mulVec,L.e.vl,Matrix.one_mulVec] using hj
  intro g
  have hr : V.integerPiMatrices z = F.induce L.σ := K.integerPi_eq _ _ _
  have hh := congrArg (fun T : Matrix (Fin (F.q*r)) (Fin r) ℤ => T.map (Int.castRingHom ℂ)) (F.induce_ref L.σ g)
  dsimp only at hh
  rw [Matrix.map_mul,Matrix.map_mul,insertAt_map,L.compares] at hh
  change V.piMatrices (A.M.point z) g.val * (insertAt F.ref * L.e.l) =
    (insertAt F.ref * L.e.l) * (ρ g).map (algebraMap ℚ ℂ)
  rw [← V.integerPiMatrices_cast,hr,← Matrix.mul_assoc,hh,RationalChange.act]
  simp only [Matrix.mul_assoc,L.e.vl,Matrix.mul_one]

end
end ZilberPink.Coordinates.DeckFiltration
