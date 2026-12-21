import ZilberPink.BKUDualEquiv
import ZilberPink.MMBracket
import ZilberPink.YRFrozenFiltration

/-!
# The action on a graph in adjoint coordinates
-/

namespace ZilberPink.Coordinates.DualLie

open HodgeSum EndHodge Set
noncomputable section

variable {r s m n : ℕ} {A : Submodule ℂ (Mat r)} {B : Submodule ℂ (Mat s)}
    {J : Submodule ℂ (Mat (s+r))}

private theorem basis_equiv {E : IntegralEmbedding (r*r) m} (h : E.space = subspace A) :
    ∃ f : Vec m ≃ₗ[ℂ] A, ∀ v, (f v).val = E.basisMap v := by
  let g := E.basisMap.codRestrict A (IntegralEmbedding.basisMap_mem h)
  have hi : Function.Injective g := fun _ _ he => E.basisMap_injective (congrArg Subtype.val he)
  have hs : Function.Surjective g := by
    intro X
    obtain ⟨v,hv⟩ := (IntegralEmbedding.basisMap_range h).ge X.property
    exact ⟨v,Subtype.ext hv⟩
  exact ⟨LinearEquiv.ofBijective g ⟨hi,hs⟩,fun _ => rfl⟩

private theorem act_basis {E : IntegralEmbedding (r*r) m} {X : Mat r} {T : Mat m}
    (ht : E.A * T = action X * E.A) (u : Vec m) :
    E.basisMap (T.mulVec u) = X * E.basisMap u * X⁻¹ := by
  rw [E.basisMap_apply,Matrix.mulVec_mulVec,ht,←Matrix.mulVec_mulVec]
  exact unpack_mulVec X X⁻¹ _

theorem ProperGraph.exists_intertwiner (h : ProperGraph A B J)
    (ha : NoProperRationalIdeal A) (hb : NoProperRationalIdeal B)
    {E : IntegralEmbedding (r*r) m} {F : IntegralEmbedding (s*s) n}
    (he : E.space = subspace A) (hf : F.space = subspace B) :
    ∃ T : Vec m ≃ₗ[ℂ] Vec n, ∀ (X : Mat r) (Y : Mat s) (U : Mat m) (W : Mat n),
      X.det ≠ 0 → Y.det ≠ 0 → block Y X ∈ normalizer J →
      E.A * U = action X * E.A → F.A * W = action Y * F.A →
      ∀ v, T (U.mulVec v) = W.mulVec (T v) := by
  obtain ⟨g,hg⟩ := h.exists_equiv ha hb
  obtain ⟨e,he⟩ := basis_equiv he
  obtain ⟨f,hf⟩ := basis_equiv hf
  let T := e.trans (g.trans f.symm)
  have ht (v : Vec m) : block (F.basisMap (T v)) (E.basisMap v) ∈ J := by
    rw [←he,←hf,show f (T v) = g (e v) from f.apply_symm_apply _]
    exact hg _
  refine ⟨T,fun X Y U W hx hy hn hu hw v => ?_⟩
  apply F.basisMap_injective
  apply h.unique_second hb (ht (U.mulVec v))
  have hh := hn.2 _ (ht v)
  rw [block_inv hy hx,block_mul,block_mul] at hh
  rw [act_basis hw,act_basis hu]
  exact hh

theorem image_step {T : Vec m ≃ₗ[ℂ] Vec n} {a : Fin m → ℤ} {b : Fin n → ℤ}
    {C : Mat m} {D : Mat n} (hc : C.det ≠ 0) (hd : D.det ≠ 0)
    (he : ∀ z : ℂ, z ≠ 0 → ∀ v, T ((torusOperator 0 a C z).mulVec v) =
      (torusOperator 0 b D z).mulVec (T v)) (p : ℤ) :
    T '' step a C p = step b D p := by
  let M := LinearMap.toMatrix' T.toLinearMap
  have hm (v) : M.mulVec v = T v := LinearMap.toMatrix'_mulVec _ _
  have h : WeightZeroMap M a C b D := by
    intro z hz
    apply Matrix.mulVec_injective
    funext v
    simp only [←Matrix.mulVec_mulVec,hm,he z hz]
  have hj : Function.Injective M.mulVec := by rw [funext hm]; exact T.injective
  have hh (v) : T v ∈ step b D p ↔ v ∈ step a C p := hm v ▸ h.injective_step_iff hc hd hj p v
  refine Subset.antisymm (by rintro _ ⟨v,hv,rfl⟩; exact (hh v).mpr hv) ?_
  intro w hw
  obtain ⟨v,rfl⟩ := T.surjective w
  exact ⟨v,(hh v).mp hw,rfl⟩

end
end ZilberPink.Coordinates.DualLie
