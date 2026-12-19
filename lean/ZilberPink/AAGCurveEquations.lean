import ZilberPink.AAGPullback

/-!
# Affine equations and integrality on the slice

Substitute the affine line into the monic relations for the
normalization. No new denominators occur.
-/

namespace ZilberPink.Coordinates.ProjectiveModel.CoverProjection

open Set Filter PrimeChart PathCover

noncomputable section

variable {X : Type} [TopologicalSpace X] {n d : ℕ} {M : ProjectiveModel X n}
    (F : M.CoverProjection d) (L : AffineSlice F.p)

theorem image_chart (v : Vec n) : v ∈ range ((F.model L).chart F.j) ↔
    (∀ p ∈ F.relations ∪ range (F.constraint L), MvPolynomial.eval v p = 0) ∧
    MvPolynomial.eval v (F.parameter L) ∉ L.P := by
  constructor
  · rintro ⟨y,rfl⟩
    let u := F.into L ((F.model L).point y)
    have hm := (F.graph (F.proj u) _).mp ⟨u,rfl,rfl⟩
    refine ⟨?_,AffineLine.coord_notMem (F.curveMap L y)⟩
    rintro p (hp | ⟨i,rfl⟩)
    · exact hm.1 _ hp
    exact mem_iInter.mp y.property.2 i (F.coord_ne _ y.property.1)
  rintro ⟨hv,hz⟩
  let z : punctured L.P := ⟨MvPolynomial.eval v (F.parameter L),hz⟩
  have he : ∀ i, MvPolynomial.eval v (F.equations i) = (L.inc z).val i := fun i =>
    ((F.constraint_iff L v i).mp (hv _ (.inr ⟨i,rfl⟩))).trans (congrFun (L.formula z).symm i)
  obtain ⟨u,hu,hw⟩ := (F.graph (L.inc z) v).mpr ⟨fun p hp => hv p (.inl hp),he⟩
  obtain ⟨y,rfl⟩ := (F.range_into L).symm.subset (show u ∈ F.proj ⁻¹' range L.inc from ⟨z,hu.symm⟩)
  exact ⟨(F.model L).value y,hw⟩

def along : Pol d →+* Polynomial ℂ :=
  MvPolynomial.eval₂Hom Polynomial.C (fun i => Polynomial.C (L.offset i) + Polynomial.X * Polynomial.C (L.velocity i))

theorem eval_along (z : ℂ) : (Polynomial.evalRingHom z).comp (F.along L) = MvPolynomial.eval (L.vector z) := by
  apply RingHom.ext
  intro p
  change Polynomial.evalRingHom z (MvPolynomial.eval₂ _ _ p) = _
  rw [MvPolynomial.eval₂_comp_left]
  have he : (Polynomial.evalRingHom z).comp Polynomial.C = RingHom.id ℂ := by ext; simp
  have hv : Polynomial.evalRingHom z ∘ (fun i => Polynomial.C (L.offset i) +
      Polynomial.X * Polynomial.C (L.velocity i)) = L.vector z := by
    funext i
    simp [AffineSlice.vector]
    exact mul_comm _ _
  rw [he,hv]
  rfl

theorem monic_slice (i : Fin n) : ∃ q : Polynomial (Polynomial ℂ), q.Monic ∧
    ∀ y, q.eval₂ (Polynomial.evalRingHom (AffineLine.coord (F.curveMap L y))) ((F.model L).chart F.j y i) = 0 := by
  obtain ⟨q,hq,he⟩ := F.monic i
  refine ⟨q.map (F.along L), hq.map _,fun y => ?_⟩
  rw [Polynomial.eval₂_map,eval_along]
  let u := (F.model L).point y
  have hv : L.vector (AffineLine.coord (F.curveMap L y)) = (F.proj (F.into L u)).val := (F.on_line L u).symm
  rw [hv]
  exact he (F.into L u)

end
end ZilberPink.Coordinates.ProjectiveModel.CoverProjection
