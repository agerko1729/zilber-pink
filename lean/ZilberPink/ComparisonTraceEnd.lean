import ZilberPink.ComparisonTensorPath
import ZilberPink.ComparisonTensorSection
import ZilberPink.MQSubquotient

/-!
# Linear Hodge quotients of the endomorphism systems

Using a section compatible with the two tori makes the
sandwich map on arbitrary endomorphisms intertwine.
-/

namespace ZilberPink.Coordinates

open EndHodge Matrix
noncomputable section

variable {r s : ℕ}

namespace MTQuotient

private def packed (P : MTQuotient r s) : Matrix (Fin (s*s)) (Fin (r*r)) ℂ :=
  LinearMap.toMatrix' ((unpackEquiv s).symm.toLinearMap.comp (P.l.comp (unpackEquiv r).toLinearMap))

private theorem packed_apply (P : MTQuotient r s) (v : Vec (r*r)) :
    P.packed.mulVec v = pack (P.l (unpack v)) :=
  LinearMap.toMatrix'_mulVec _ _

private theorem packed_rational (P : MTQuotient r s) (σ : ℂ ≃+* ℂ) : P.packed.map σ = P.packed := by
  ext i j
  let X := unpack (Pi.single j (1 : ℂ))
  have he : X.map σ = X := by ext u v; simp [X,unpack,Pi.single_apply,apply_ite]
  have hf := P.l_map σ X
  rw [he] at hf
  exact congrFun (congrArg pack hf.symm) i

private theorem packed_surjective (P : MTQuotient r s) : Function.Surjective P.packed.mulVec := by
  intro v
  refine ⟨pack (P.sectionMap * unpack v * P.q),?_⟩
  rw [packed_apply,unpack_pack,l_apply]
  rw [← Matrix.mul_assoc P.q,← Matrix.mul_assoc P.q,P.right_inv,Matrix.one_mul,Matrix.mul_assoc,P.right_inv,
    Matrix.mul_one,pack_unpack]

private theorem packed_intertwines (P : MTQuotient r s) {A : Mat r} {B : Mat s}
    (ha : A.det ≠ 0) (hb : B.det ≠ 0) (h : P.q*A = B*P.q) (he : P.sectionMap*B = A*P.sectionMap) :
    P.packed * action A = action B * P.packed := by
  have hi : A⁻¹ * P.sectionMap = P.sectionMap * B⁻¹ := by
    have hh := congrArg (fun X => A⁻¹*X*B⁻¹) he
    simpa only [← Matrix.mul_assoc A⁻¹ A,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr ha),Matrix.one_mul,
      Matrix.mul_assoc,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hb),Matrix.mul_one] using hh
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  apply (unpackEquiv s).injective
  change unpack ((P.packed * action A).mulVec v) = unpack ((action B * P.packed).mulVec v)
  simp only [← mulVec_mulVec,packed_apply,unpack_pack,action,unpack_mulVec,l_apply]
  rw [← Matrix.mul_assoc P.q,← Matrix.mul_assoc P.q,h]
  simp only [Matrix.mul_assoc,hi]

theorem Compatible.end_quotient {P : MTQuotient r s} {w : ℤ} {a : Fin r → ℤ} {b : Fin s → ℤ}
    {Q R} {A : Mat r} {B : Mat s} (h : P.Compatible w a A b B)
    (ha : Polarized w a Q A) (hb : Polarized w b R B) :
    ∃ D : MTQuotient (r*r) (s*s), D.Compatible 0 (label a) (action A) (label b) (action B) := by
  obtain ⟨J,hJ,hr,ht⟩ := h.exists_section ha hb
  let K : MTQuotient r s := ⟨P.q,J,hJ,P.rational_q,hr⟩
  obtain ⟨D,hD⟩ := exists_of_surjective K.packed K.packed_rational K.packed_surjective
  refine ⟨D,fun z hz => ?_⟩
  rw [hD,← action_torusOperator w a ha.basis hz,← action_torusOperator w b hb.basis hz]
  exact K.packed_intertwines (torus_invertible _ _ _ ha.basis (torusOperator_mem _ _ _ ha.basis hz))
    (torus_invertible _ _ _ hb.basis (torusOperator_mem _ _ _ hb.basis hz)) (h z hz) (ht z hz)

end MTQuotient

theorem Variation.LocalHodgeQuotient.endomorphisms {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
    {n : ℕ} {M : ProjectiveModel X n} {V : Variation M r} {W : Variation M s}
    (h : V.LocalHodgeQuotient W) (hs : M.Smooth) :
    V.endomorphisms.LocalHodgeQuotient W.endomorphisms := by
  refine of_pointwise hs ?_ (fun x => ?_)
  · rfl
  obtain ⟨P,hP⟩ := h.pointwise x
  have hw := W.polarized x x (W.covers x)
  rw [← h.1] at hw
  exact hP.end_quotient (V.polarized x x (V.covers x)) hw

end
end ZilberPink.Coordinates
