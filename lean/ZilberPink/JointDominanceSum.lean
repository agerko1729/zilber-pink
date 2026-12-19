import ZilberPink.MultisectionMarking
import ZilberPink.MRTransport
import ZilberPink.FFColumns

/-!
# Combining moving inclusions

Two loop inclusions give an inclusion for the direct sum.
When the two subsystems span the monodromy Lie algebra,
their sum contains the original moving representation.
-/

namespace ZilberPink.Coordinates

open Function Set HodgeSum
noncomputable section

namespace Variation

variable {A : ModelObj} {r s t u : ℕ} {z : A.X}

theorem directSum_pi (V : Variation A.M r) (W : Variation A.M s) (hw : V.weight = W.weight)
    (g : A.M.Loops z) :
    (V.directSum W hw).piMatrices (A.M.point z) g =
      block (V.piMatrices (A.M.point z) g) (W.piMatrices (A.M.point z) g) := by
  obtain ⟨γ,hγ⟩ := Path.Homotopic.Quotient.mk_surjective g.toPath
  change FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = g at hγ
  subst g
  exact V.directSum_transport W hw γ

private def blockMap (X : Matrix (Fin r) (Fin t) ℂ) (Y : Matrix (Fin s) (Fin u) ℂ) :
    Vec (t+u) →ₗ[ℂ] Vec (r+s) where
  toFun v := Fin.append (X.mulVec (left v)) (Y.mulVec (right v))
  map_add' v w := by
    apply ext_vec
    · rw [show ∀ a b : Vec (r+s), left (a + b) = left a + left b from fun _ _ => rfl]
      simp only [left_append,show left (v+w) = left v + left w from rfl,Matrix.mulVec_add]
    · rw [show ∀ a b : Vec (r+s), right (a + b) = right a + right b from fun _ _ => rfl]
      simp only [right_append,show right (v+w) = right v + right w from rfl,Matrix.mulVec_add]
  map_smul' c v := by
    apply ext_vec
    · rw [RingHom.id_apply,show ∀ a : Vec (r+s), left (c • a) = c • left a from fun _ => rfl]
      simp only [left_append,show left (c • v) = c • left v from rfl,Matrix.mulVec_smul]
    · rw [RingHom.id_apply,show ∀ a : Vec (r+s), right (c • a) = c • right a from fun _ => rfl]
      simp only [right_append,show right (c • v) = c • right v from rfl,Matrix.mulVec_smul]

variable {V : Variation A.M r} {W : Variation A.M s} {D : Variation A.M t} {B : Variation A.M u}

theorem LoopInclusion.directSum (h : V.LoopInclusion D z) (h' : W.LoopInclusion B z)
    (hw : V.weight = W.weight) (hw' : D.weight = B.weight) :
    (V.directSum W hw).LoopInclusion (D.directSum B hw') z := by
  obtain ⟨X,hX,he⟩ := h
  obtain ⟨Y,hY,hf⟩ := h'
  let M := LinearMap.toMatrix' (blockMap X Y)
  have hM (v) : M.mulVec v = Fin.append (X.mulVec (left v)) (Y.mulVec (right v)) :=
    LinearMap.toMatrix'_mulVec _ _
  refine ⟨M,fun v w hh => ext_vec (hX ?_) (hY ?_),fun g => Matrix.ext_iff_mulVec.mpr fun v => ?_⟩
  · simpa only [hM,left_append] using congrArg left hh
  · simpa only [hM,right_append] using congrArg right hh
  rw [directSum_pi,directSum_pi,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,hM,hM,left_mulVec,right_mulVec]
  apply ext_vec
  · rw [left_mulVec,left_append,left_append,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,he]
  · rw [right_mulVec,right_append,right_append,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,hf]

open EndHodge

theorem MonodromySplit.loopInclusion_sum (M : V.MonodromySplit A.smooth z)
    {E : IntegralEmbedding (r*r) s} {F : IntegralEmbedding (r*r) t}
    (D : (V.based A.smooth z).endomorphisms.Subsystem E)
    (B : (V.based A.smooth z).endomorphisms.Subsystem F)
    (h : E.space ⊔ F.space = V.monodromySpace z) :
    (D.variation.directSum B.variation rfl).LoopInclusion M.moving.variation z := by
  let P := (unpackEquiv r).toLinearMap.comp (E.joinColumns F).mulVecLin
  have hp (v) : P v = E.basisMap (left v) + F.basisMap (right v) := by
    change unpack ((E.joinColumns F).mulVec v) = _
    rw [E.joinColumns_mulVec]
    rfl
  refine M.exists_inclusion_of_adjoint _ P ?_ (fun g v => ?_)
  · intro T ht
    have hm : pack T ∈ (E.joinColumns F).mulVecLin.range := by
      rw [E.range_joinColumns,h]
      exact (pack_mem_lieSubspace (V.rational_algebraicMonodromy z)).mpr ht
    obtain ⟨v,hv⟩ := hm
    exact ⟨v,(congrArg unpack hv).trans (unpack_pack T)⟩
  rw [hp,hp,directSum_pi,left_mulVec,right_mulVec,D.basis_pi,B.basis_pi,mul_add,add_mul]

end Variation
end
end ZilberPink.Coordinates
