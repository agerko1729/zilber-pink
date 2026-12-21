import ZilberPink.BKUCoupledRelation
import ZilberPink.BKUDualAction

/-!
# Expressing a subdirect sum in two adjoint bases
-/

namespace ZilberPink.Coordinates.CoupledLie

open Set Function Matrix HodgeSum EndHodge
noncomputable section

variable {r s m n : ℕ} (E : IntegralEmbedding (r*r) m) (F : IntegralEmbedding (s*s) n)
    {A : Submodule ℂ (Mat r)} {B : Submodule ℂ (Mat s)}
    (J : Submodule ℂ (Mat (s+r)))

def relate : Relations m n :=
  J.comap ((Transvection.blocks s r).comp
    ((F.basisMap.comp (LinearMap.snd ℂ (Vec m) (Vec n))).prod
      (E.basisMap.comp (LinearMap.fst ℂ (Vec m) (Vec n)))))

theorem map_basis (σ : ℂ ≃+* ℂ) (v : Vec m) : (E.basisMap v).map σ = E.basisMap (σ ∘ v) := by
  have h : σ ∘ E.A.mulVec v = E.A.mulVec (σ ∘ v) := by
    funext i
    have hh := σ.toRingHom.map_mulVec E.A v i
    change σ (E.A.mulVec v i) = (E.A.map σ).mulVec (σ ∘ v) i at hh
    rwa [E.rational_A] at hh
  exact congrArg unpack h

variable {E F J} (h : DualLie.ProperGraph A B J)
    (he : E.space = subspace A) (hf : F.space = subspace B)

include h in
theorem rational_relate (σ : ℂ ≃+* ℂ) {x : Vec m} {y : Vec n} (hk : (x,y) ∈ relate E F J) :
    (σ ∘ x,σ ∘ y) ∈ relate E F J := by
  have hh : (block (F.basisMap y) (E.basisMap x)).map σ.toRingHom ∈ J := h.rational σ _ hk
  change block (F.basisMap (σ ∘ y)) (E.basisMap (σ ∘ x)) ∈ J
  rw [block_map] at hh
  rw [←map_basis,←map_basis]
  exact hh

include h he hf in
theorem onto_first (x : Vec m) : ∃ y, (x,y) ∈ relate E F J := by
  obtain ⟨Y,hY,h'⟩ := h.ontoFirst _ (IntegralEmbedding.basisMap_mem he x)
  obtain ⟨y,rfl⟩ := (IntegralEmbedding.basisMap_range hf).ge hY
  exact ⟨y,h'⟩

include h he hf in
theorem onto_second (y : Vec n) : ∃ x, (x,y) ∈ relate E F J := by
  obtain ⟨X,hX,h'⟩ := h.ontoSecond _ (IntegralEmbedding.basisMap_mem hf y)
  obtain ⟨x,rfl⟩ := (IntegralEmbedding.basisMap_range he).ge hX
  exact ⟨x,h'⟩

theorem invariant {X : Mat r} {Y : Mat s} {T : Mat m} {R : Mat n}
    (hx : X.det ≠ 0) (hy : Y.det ≠ 0) (hn : block Y X ∈ normalizer J)
    (ht : E.A * T = action X * E.A) (hr : F.A * R = action Y * F.A)
    {u : Vec m} {v : Vec n} (hu : (u,v) ∈ relate E F J) :
    (T.mulVec u,R.mulVec v) ∈ relate E F J := by
  have hh := hn.2 (block (F.basisMap v) (E.basisMap u)) hu
  rw [block_inv hy hx,block_mul,block_mul] at hh
  change block (F.basisMap (R.mulVec v)) (E.basisMap (T.mulVec u)) ∈ J
  simp only [IntegralEmbedding.basisMap_apply,mulVec_mulVec,ht,hr]
  rw [←mulVec_mulVec,←mulVec_mulVec,action,action,unpack_mulVec,unpack_mulVec]
  exact hh

def leftBlock (s r : ℕ) : Mat s →ₗ[ℂ] Mat (s+r) :=
  (Transvection.blocks s r).comp (LinearMap.inl ℂ (Mat s) (Mat r))

def part (F : IntegralEmbedding (s*s) n) (P : Mat n) : Submodule ℂ (Mat s) :=
  P.mulVecLin.range.map F.basisMap

include h he hf in
theorem span_blocks (P : Complement (axis (relate E F J))) (X : Mat r) (hX : X ∈ A)
    (Y : Mat s) (hY : Y ∈ B) : block Y X ∈ J ⊔ (part F P.val).map (leftBlock s r) := by
  obtain ⟨x,rfl⟩ := (IntegralEmbedding.basisMap_range he).ge hX
  obtain ⟨y,rfl⟩ := (IntegralEmbedding.basisMap_range hf).ge hY
  obtain ⟨z,hz⟩ := onto_first h he hf x
  let w := P.val.mulVec (y-z)
  have ht : (x,y-w) ∈ relate E F J := by
    have hw : (0,(y-z)-w) ∈ relate E F J := P.diff (y-z)
    have hh := (relate E F J).add_mem hz hw
    rwa [Prod.mk_add_mk,add_zero,show z+((y-z)-w) = y-w by abel] at hh
  refine Submodule.mem_sup.mpr ⟨block (F.basisMap (y-w)) (E.basisMap x),ht,leftBlock s r (F.basisMap w),
    ⟨_,⟨w,⟨y-z,rfl⟩,rfl⟩,rfl⟩,?_⟩
  change Transvection.blocks s r (F.basisMap (y-w), E.basisMap x) +
    Transvection.blocks s r (F.basisMap w,0) = _
  rw [←map_add,Prod.mk_add_mk,add_zero,←map_add,sub_add_cancel]
  rfl

end
end ZilberPink.Coordinates.CoupledLie
