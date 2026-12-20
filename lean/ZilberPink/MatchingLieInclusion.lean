import ZilberPink.PointRealizationAdjoint

/-!
# Injective maps between adjoint coordinates

This is the inclusion case of the coordinate calculation
in `exists_adjoint_quotient`.
-/

namespace ZilberPink.Coordinates.IntegralEmbedding

open Set EndHodge

variable {r s t m : ℕ} (I : IntegralEmbedding (r*r) m) (K : IntegralEmbedding (s*s) t)
    {J : Submodule ℂ (Mat r)}

theorem exists_adjoint_inclusion (hI : I.space = subspace J) (F : Mat r →ₗ[ℂ] Mat s)
    (hF : ∀ (σ : ℂ ≃+* ℂ) X, X ∈ J → F (X.map σ) = (F X).map σ)
    (hK : subspace (J.map F) ≤ K.space) (hi : InjOn F (J : Set (Mat r))) :
    ∃ R : Matrix (Fin t) (Fin m) ℂ, (∀ σ : ℂ ≃+* ℂ, R.map σ = R) ∧ Function.Injective R.mulVec ∧
      ∀ (A : Mat r) (B : Mat s),
        (∀ X ∈ J, A * X * A⁻¹ ∈ J ∧ F (A * X * A⁻¹) = B * F X * B⁻¹) →
          R * I.Ad A = K.Ad B * R := by
  let f := (unpackEquiv s).symm.toLinearMap.comp (F.comp ((unpackEquiv r).toLinearMap.comp I.A.mulVecLin))
  let Y := LinearMap.toMatrix' f
  have hy (v : Vec m) : Y.mulVec v = pack (F (unpack (I.A.mulVec v))) := LinearMap.toMatrix'_mulVec f v
  have hmem (v : Vec m) : unpack (I.A.mulVec v) ∈ J := mem_subspace.mp (hI ▸ I.mem_space v)
  have hk (v : Vec m) : Y.mulVec v ∈ K.space := by
    rw [hy]
    apply hK
    rw [mem_subspace,unpack_pack]
    exact ⟨_,hmem v,rfl⟩
  have hr (σ : ℂ ≃+* ℂ) : Y.map σ = Y := by
    ext i j
    let X := unpack (I.A.mulVec (Pi.single j 1))
    have he : X.map σ = X := by
      unfold X
      rw [Matrix.mulVec_single_one]
      ext u v
      exact congrFun (congrFun (I.rational_A σ) (Segre.index u v)) j
    have hh := hF σ X (hmem (Pi.single j 1))
    rw [he] at hh
    exact congrFun (congrArg pack hh.symm) i
  let R := K.L * Y
  have hR : Function.Injective R.mulVec := by
    intro v w h
    have h' := congrArg K.A.mulVec h
    simp only [R,← Matrix.mulVec_mulVec,K.project (hk v),K.project (hk w)] at h'
    rw [hy,hy] at h'
    apply I.injective
    apply (unpackEquiv r).injective
    apply hi (hmem v) (hmem w)
    exact (unpackEquiv s).symm.injective h'
  have hrat (σ : ℂ ≃+* ℂ) : R.map σ = R := by
    unfold R
    rw [Matrix.map_mul, hr, show K.L.map σ = K.L from K.coordinates.rational_q σ]
  refine ⟨R,hrat,hR,fun A B h => ?_⟩
  have ha : action A * I.A = I.A * I.Ad A := by
    symm
    apply I.induce
    rw [hI]
    intro v hv
    change unpack ((pair A A⁻¹).mulVec v) ∈ J
    rw [unpack_mulVec]
    exact (h _ hv).1
  have hb : Y * I.Ad A = action B * Y := by
    apply Matrix.ext_iff_mulVec.mpr
    intro v
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hy, hy, Matrix.mulVec_mulVec, ← ha, ← Matrix.mulVec_mulVec]
    apply (unpackEquiv s).injective
    change unpack (pack (F (unpack ((pair A A⁻¹).mulVec (I.A.mulVec v))))) =
      unpack ((pair B B⁻¹).mulVec (pack (F (unpack (I.A.mulVec v)))))
    rw [unpack_pack, unpack_mulVec, unpack_mulVec, unpack_pack]
    exact (h _ (hmem v)).2
  have he : K.A * R = Y := by
    apply Matrix.ext_iff_mulVec.mpr
    intro v
    simp only [R, ← Matrix.mulVec_mulVec]
    exact K.project (hk v)
  change (K.L * Y) * I.Ad A = (K.L * action B * K.A) * R
  rw [Matrix.mul_assoc, hb, Matrix.mul_assoc, he, Matrix.mul_assoc]

end ZilberPink.Coordinates.IntegralEmbedding
