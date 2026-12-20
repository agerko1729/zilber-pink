import ZilberPink.ARRegularHom
import ZilberPink.MRSpan

/-!
# Intertwining rational representations on a subspace

If the Hodge torus preserves the graph of a rational map on a
rational subspace, the two actions intertwine there throughout
the point group. We take the rational closure of the semigroup
preserving the graph and extend its equations by regularity.
-/

namespace ZilberPink.Coordinates.AnchorSpread

open Set Matrix
noncomputable section

variable {r s : ℕ}

private theorem change_map (e : RationalChange s) (σ : ℂ ≃+* ℂ) (v : Vec s) :
    σ ∘ e.l.mulVec v = e.l.mulVec (σ ∘ v) := by
  funext i
  have h := σ.toRingHom.map_mulVec e.l v i
  change σ _ = (e.l.map σ).mulVec (σ ∘ v) i at h
  rwa [e.map_l_aut] at h

private theorem regular_mulVec {F : Mat r → Mat s} (hf : ∀ i j, FrameRegular (fun A => F A i j))
    (v : Vec s) (i : Fin s) : FrameRegular (fun A => (F A).mulVec v i) :=
  FrameRegular.sum Finset.univ fun j => (hf i j).mul (FrameRegular.const (v j))

theorem intertwines {w : ℤ} {a : Fin r → ℤ} {B : Mat r} (hB : B.det ≠ 0)
    {F K : Mat r → Mat s} (hf : RegularHom (pointGroup w a B) F) (hk : RegularHom (pointGroup w a B) K)
    {R : Submodule ℂ (Vec s)} {e : RationalChange s}
    (hr : ∀ (σ : ℂ ≃+* ℂ) v, v ∈ R → σ ∘ v ∈ R)
    (ht : ∀ T ∈ hodgeTorus w a B, ∀ v ∈ R,
      (F T).mulVec v ∈ R ∧ e.l.mulVec ((F T).mulVec v) = (K T).mulVec (e.l.mulVec v))
    {A : Mat r} (hA : A ∈ pointGroup w a B) {v : Vec s} (hv : v ∈ R) :
    e.l.mulVec ((F A).mulVec v) = (K A).mulVec (e.l.mulVec v) := by
  let G := pointGroup w a B
  have hG : RationalGroup G := rational_pointGroup w a B hB
  let S := {T ∈ G | ∀ u ∈ R,
    (F T).mulVec u ∈ R ∧ e.l.mulVec ((F T).mulVec u) = (K T).mulVec (e.l.mulVec u)}
  have h₁ : 1 ∈ S := by
    refine ⟨hG.one_mem,fun u hu => ?_⟩
    rw [hf.one,hk.one,one_mulVec,one_mulVec]
    exact ⟨hu,rfl⟩
  have hm : ∀ T ∈ S, ∀ U ∈ S, T*U ∈ S := by
    rintro T ⟨hT,H⟩ U ⟨hU,L⟩
    refine ⟨hG.mul_mem T hT U hU,fun u hu => ?_⟩
    rw [hf.mul T hT U hU,hk.mul T hT U hU,←mulVec_mulVec,←mulVec_mulVec,←(L u hu).2]
    exact H _ (L u hu).1
  have hs : ∀ (σ : ℂ ≃+* ℂ) T, T ∈ S → T.map σ ∈ S := by
    rintro σ T ⟨hT,H⟩
    refine ⟨hG.map_mem σ hT,fun u hu => ?_⟩
    let b := σ.symm ∘ u
    have hb : σ ∘ b = u := funext fun i => σ.apply_symm_apply _
    have he := H b (hr σ.symm u hu)
    have he' (L : Mat s) (t : Vec s) : (L.map σ).mulVec (σ ∘ t) = σ ∘ L.mulVec t :=
      funext fun i => (σ.toRingHom.map_mulVec L t i).symm
    rw [hf.map σ T hT,hk.map σ T hT,←hb,he',←change_map e σ b,he',←change_map]
    exact ⟨hr σ _ he.1,congrArg (fun t => σ ∘ t) he.2⟩
  have hS : RationalGroup (frameClosure S) := RegularHom.rational_closure h₁ hm hs
  have hAS : A ∈ frameClosure S := by
    apply pointGroup_le w a B hS _ hA
    intro T hT
    exact ⟨torus_invertible w a B hB hT,MatrixWords.subset_affine S ⟨torus_le_pointGroup w a B hT,ht T hT⟩⟩
  funext i
  have hL : FrameRegular (fun T => e.l.mulVec ((F T).mulVec v) i) :=
    FrameRegular.sum Finset.univ fun j => (FrameRegular.const (e.l i j)).mul (regular_mulVec hf.regular v j)
  have hR := regular_mulVec hk.regular (e.l.mulVec v) i
  have he : FrameRegular (fun T => e.l.mulVec ((F T).mulVec v) i - (K T).mulVec (e.l.mulVec v) i) := by
    simpa only [neg_one_mul,sub_eq_add_neg] using hL.add ((FrameRegular.const (-1)).mul hR)
  exact sub_eq_zero.mp (he.zero_of_mem_closure (S:=S) (fun _ h => hG.det_ne h.1)
    (fun _ h => sub_eq_zero.mpr (congrFun (h.2 v hv).2 i)) hAS)

end
end ZilberPink.Coordinates.AnchorSpread
