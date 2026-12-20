import ZilberPink.MixedWordsFrame
import ZilberPink.FrickeIdealFrame

/-!
# Transporting projections in coordinates for the Killing form
-/

namespace ZilberPink.Fuchsian.MixedWords

open Coordinates Matrix Module Set FrickeIdeal
noncomputable section

variable {r : ℕ} {K : LinearMap.BilinForm ℂ (Vec r)} {E F : ComplexEmbedding r 3}
  {T : Mat r} {U W : Submodule ℂ (Vec r)}

private theorem kills (he : Adapted K E) (hu : E.space = U) (ho : ∀ v ∈ U, ∀ w ∈ W, K v w = 0)
    {w : Vec r} (hw : w ∈ W) : (proj E).mulVec w = 0 := by
  have hl : E.L.mulVec w = 0 := by
    ext i
    rw [he]
    exact ho _ (hu ▸ (show E.A.col i ∈ E.space by rw [← mulVec_single_one];exact E.mem_space _)) _ hw
  rw [proj,← mulVec_mulVec,hl,mulVec_zero]

private theorem fixes (hu : E.space = U) {v : Vec r} (hv : v ∈ U) : (proj E).mulVec v = v := by
  rw [proj,← mulVec_mulVec,E.project (hu.symm ▸ hv)]

theorem sum_proj (he : Adapted K E) (hf : Adapted K F) (hu : E.space = U) (hw : F.space = W)
    (ht : U ⊔ W = ⊤) (ho : ∀ v ∈ U, ∀ w ∈ W, K v w = 0)
    (ho' : ∀ v ∈ W, ∀ w ∈ U, K v w = 0) : proj E + proj F = 1 := by
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  obtain ⟨u,hu',w,hw',rfl⟩ := Submodule.mem_sup.mp (show v ∈ U ⊔ W by rw [ht];trivial)
  rw [one_mulVec,add_mulVec,mulVec_add,mulVec_add,fixes hu hu',fixes hw hw',
    kills he hu ho hw',kills hf hw ho' hu',zero_add,add_zero]

theorem transport_proj (he : Adapted K E) (hf : Adapted K F) (hi : ∀ v w, K (T.mulVec v) (T.mulVec w) = K v w)
    (h : MapsTo T.mulVec E.space F.space) : T*proj E = proj F*T := by
  let R : Mat 3 := F.L*T*E.A
  have ha (v : Vec 3) : F.A.mulVec (R.mulVec v) = T.mulVec (E.A.mulVec v) := by
    rw [show R = F.L*T*E.A from rfl,← mulVec_mulVec,← mulVec_mulVec,F.project (h (E.mem_space v))]
  have hl (v : Vec r) : R.transpose.mulVec (F.L.mulVec (T.mulVec v)) = E.L.mulVec v := by
    ext i
    change (R.col i) ⬝ᵥ _ = E.L.mulVec v i
    rw [← hf.pair,← mulVec_single_one,ha,hi,mulVec_single_one,he]
  have ho : R.transpose*R = 1 := by
    refine Matrix.ext_iff_mulVec.mpr fun v => ?_
    rw [← mulVec_mulVec,← F.leftInverse (R.mulVec v),ha,hl,E.leftInverse,one_mulVec]
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  simp only [proj,← mulVec_mulVec]
  rw [← ha,← hl,mulVec_mulVec _ R R.transpose,mul_eq_one_comm.mp ho,one_mulVec]

theorem exists_frames {G : Set (Mat r)} (hs : K.IsSymm) (hn : K.Nondegenerate)
    (hi : ∀ T ∈ G, ∀ v w, K (T.mulVec v) (T.mulVec w) = K v w) (ht : U ⊔ W = ⊤)
    (ho : ∀ v ∈ U, ∀ w ∈ W, K v w = 0) (hu : finrank ℂ U = 3) (hw : finrank ℂ W = 3)
    (hd : ∀ T ∈ G, MapsTo T.mulVec U U ∨ MapsTo T.mulVec U W) : Nonempty (Frames G) := by
  have ho' : ∀ v ∈ W, ∀ w ∈ U, K v w = 0 := fun v hv w hw => (hs.eq _ _).trans (ho w hw v hv)
  have hN (A B : Submodule ℂ (Vec r)) (ha : A ⊔ B = ⊤) (hb : ∀ v ∈ A, ∀ w ∈ B, K v w = 0)
      (v) (hv : v ∈ A) (hh : ∀ w ∈ A, K v w = 0) : v = 0 := by
    apply hn.1 v
    intro w
    obtain ⟨u,hu,t,ht,rfl⟩ := Submodule.mem_sup.mp (show w ∈ A ⊔ B by rw [ha];trivial)
    rw [map_add,hh u hu,hb v hv t ht,add_zero]
  have h₁ := exists_embedding hs U (hN U W ht ho)
  have h₂ := exists_embedding hs W (hN W U ((sup_comm _ _).trans ht) ho')
  rw [hu] at h₁
  rw [hw] at h₂
  obtain ⟨E,he,he'⟩ := h₁
  obtain ⟨F,hf,hf'⟩ := h₂
  refine ⟨⟨E,F,sum_proj he' hf' he hf ht ho ho',?_,
    fun T hT he => he'.orthogonal he (hi T hT),fun T hT hf => hf'.orthogonal hf (hi T hT)⟩⟩
  intro T hT
  rcases hd T hT with h|h
  · exact Or.inl (transport_proj he' he' (hi T hT) (by rwa [he]))
  exact Or.inr (transport_proj he' hf' (hi T hT) (by rwa [he,hf]))

end
end ZilberPink.Fuchsian.MixedWords
