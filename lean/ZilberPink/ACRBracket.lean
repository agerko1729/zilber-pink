import ZilberPink.ACRAdjoint

/-!
# The moving bracket and the character

First work in arbitrary adjoint coordinates of the same
rank. Conjugation respects commutators. Extend the induced
based Lie isomorphism to a flat isomorphism on the base.
-/

namespace ZilberPink.Coordinates.Variation

open Set EndHodge

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r s t : ℕ}
    {M : ProjectiveModel X n} {V W : Variation M r} {z : X} {hs : M.Smooth}

structure AdjointCoordinates (V : Variation M r) (z : X) (D : IntegralEmbedding (s*s) r) : Prop where
  inj : Function.Injective D.bracketMatrix.mulVec
  range_eq : D.bracketMatrix.mulVecLin.range = V.monodromySpace z
  bracket : ∀ x y, D.adjointMap ℂ (D.br ℂ x y) =
    D.adjointMap ℂ x * D.adjointMap ℂ y - D.adjointMap ℂ y * D.adjointMap ℂ x
  along : ∀ {x y : X} (γ : Path (M.point x) (M.point y)),
    D.bracketMatrix * (V.transportChange γ).l = action (V.transportChange γ).l * D.bracketMatrix

theorem MonodromySplit.adjointCoordinates (D : V.MonodromySplit hs z) :
    D.moving.variation.AdjointCoordinates z D.E :=
  ⟨D.bracketMatrix_injective,D.bracketMatrix_range,D.E.adjoint_br ℂ D.moving_br_matrix,D.bracketMatrix_transport⟩

namespace AdjointCoordinates

variable {D : IntegralEmbedding (s*s) r} {E : IntegralEmbedding (t*t) r}
    (hD : V.AdjointCoordinates z D) (hE : W.AdjointCoordinates z E)

include hD hE in
omit [IrreducibleSpace X] in
theorem preserves_bracket {e f : RationalChange r}
    (h : E.bracketMatrix * f.l = action e.l * D.bracketMatrix) (x y : Vec r) :
    f.l.mulVec (D.br ℂ x y) = E.br ℂ (f.l.mulVec x) (f.l.mulVec y) := by
  have he (v : Vec r) : E.adjointMap ℂ (f.l.mulVec v) = e.act (D.adjointMap ℂ v) := by
    change unpack ((E.structureMatrix.map (Int.castRingHom ℂ)).mulVec (f.l.mulVec v)) =
      e.l * unpack ((D.structureMatrix.map (Int.castRingHom ℂ)).mulVec v) * e.v
    rw [E.structureMatrix_complex,D.structureMatrix_complex,Matrix.mulVec_mulVec,h,
      ← Matrix.mulVec_mulVec,action,unpack_mulVec,Matrix.inv_eq_right_inv e.lv]
  have hi : Function.Injective (E.adjointMap ℂ) := by
    intro u v hh
    change unpack ((E.structureMatrix.map (Int.castRingHom ℂ)).mulVec u) =
      unpack ((E.structureMatrix.map (Int.castRingHom ℂ)).mulVec v) at hh
    rw [E.structureMatrix_complex] at hh
    exact hE.inj ((unpackEquiv r).injective hh)
  apply hi
  rw [he, hD.bracket, hE.bracket, he, he, ← e.act_mul, ← e.act_mul]
  simp only [RationalChange.act, mul_sub, sub_mul]

include hD hE in
theorem exists_bracket_iso (hs : M.Smooth)
    (h : ∀ γ : Path (M.point z) (M.point z), (V.transportChange γ).l.trace = (W.transportChange γ).l.trace) :
    ∃ J : V.RationalTransportIso W, ∀ x u v,
      (J.change x).l.mulVec (D.br ℂ u v) = E.br ℂ ((J.change x).l.mulVec u) ((J.change x).l.mulVec v) := by
  obtain ⟨e, he⟩ := V.exists_rationalChange_of_loop_trace W z hs h
  obtain ⟨f, hf⟩ := exists_adjoint_change he hD.inj hE.inj hD.range_eq hE.range_eq
    D.rational_bracketMatrix E.rational_bracketMatrix
  obtain ⟨J, hJ⟩ := V.exists_rationalTransportIso W z hs f (fun γ =>
    intertwines_of_adjoint_change hE.inj hf (he γ) (hD.along γ) (hE.along γ))
  refine ⟨J, fun x u v => ?_⟩
  letI := M.pathConnected_points
  let γ := PathConnectedSpace.somePath (M.point x) (M.point z)
  let A := V.transportChange γ
  let B := W.transportChange γ
  have hp (w : Vec r) : B.l.mulVec ((J.change x).l.mulVec w) = f.l.mulVec (A.l.mulVec w) := by
    have ht := congrArg RationalChange.l (J.path γ)
    change (J.change z).l * A.l = B.l * (J.change x).l at ht
    rw [hJ] at ht
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ht]
  apply (show Function.Injective B.l.mulVec from B.flatEquiv.injective)
  rw [hp, hD.preserves_bracket hD (hD.along γ), hD.preserves_bracket hE hf,
    hE.preserves_bracket hE (hE.along γ), hp, hp]

end AdjointCoordinates
end ZilberPink.Coordinates.Variation
