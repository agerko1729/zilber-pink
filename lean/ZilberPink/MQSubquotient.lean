import ZilberPink.MIAction
import ZilberPink.TSSubquotient
import ZilberPink.EASaturation

/-!
# Subquotients of conjugation actions

A map on a rational matrix space need only be rational on
that space. Its image, given in integral coordinates, is a
rational subquotient of the ambient endomorphism space.
The same projection works for all intertwining operators.
-/

namespace ZilberPink.Coordinates.IntegralEmbedding

open Set EndHodge

variable {r s t : ℕ} (K : IntegralEmbedding (s*s) t) {J : Submodule ℂ (Mat r)}

theorem exists_adjoint_subquotient (hJ : RationalSpace J) (F : Mat r →ₗ[ℂ] Mat s)
    (hF : ∀ (σ : ℂ ≃+* ℂ) X, X ∈ J → F (X.map σ) = (F X).map σ)
    (hK : K.space = subspace (J.map F)) :
    ∃ P : RationalSubquotient (r*r) t, ∀ (A : Mat r) (B : Mat s),
      (∀ X ∈ J, A * X * A⁻¹ ∈ J ∧ F (A * X * A⁻¹) = B * F X * B⁻¹) →
      P.Intertwines (action A) (K.Ad B) := by
  obtain ⟨m, a, l, hl, hI⟩ := exists_integral_embedding (subspace J) (fun σ v hv => hJ σ (unpack v) hv)
  let I : IntegralEmbedding (r*r) m := ⟨a, l, hl⟩
  change I.space = subspace J at hI
  let f := (unpackEquiv s).symm.toLinearMap.comp (F.comp ((unpackEquiv r).toLinearMap.comp I.A.mulVecLin))
  let Y := LinearMap.toMatrix' f
  have hy (v : Vec m) : Y.mulVec v = pack (F (unpack (I.A.mulVec v))) := LinearMap.toMatrix'_mulVec f v
  have hmem (v : Vec m) : unpack (I.A.mulVec v) ∈ J := mem_subspace.mp (hI ▸ I.mem_space v)
  have hk (v : Vec m) : Y.mulVec v ∈ K.space := by
    rw [hy, hK, mem_subspace, unpack_pack]
    exact ⟨_, hmem v, rfl⟩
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
  have hR : Function.Surjective R.mulVec := by
    intro u
    have hu := mem_subspace.mp (hK ▸ K.mem_space u)
    obtain ⟨X, hX, he⟩ := hu
    have hx : pack X ∈ I.space := by rw [hI, mem_subspace, unpack_pack]; exact hX
    refine ⟨I.L.mulVec (pack X), ?_⟩
    unfold R
    rw [← Matrix.mulVec_mulVec, hy, I.project hx, unpack_pack, he, pack_unpack]
    exact K.leftInverse u
  have hrat (σ : ℂ ≃+* ℂ) : R.map σ = R := by
    unfold R
    rw [Matrix.map_mul, hr, show K.L.map σ = K.L from K.coordinates.rational_q σ]
  refine ⟨⟨m, I.A, R, I.injective, hR, I.rational_A, hrat⟩, fun A B h => ?_⟩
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
  refine ⟨I.Ad A, ha, ?_⟩
  change (K.L * Y) * I.Ad A = (K.L * action B * K.A) * R
  rw [Matrix.mul_assoc, hb, Matrix.mul_assoc, he, Matrix.mul_assoc]

end ZilberPink.Coordinates.IntegralEmbedding
