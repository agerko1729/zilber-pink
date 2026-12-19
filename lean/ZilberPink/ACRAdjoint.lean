import ZilberPink.MNTransport
import ZilberPink.AANLoopChange

/-!
# From an intertwiner to an intertwiner of adjoint coordinates

An isomorphism of loop representations acts by conjugation
on their monodromy Lie algebras. In faithful rational
coordinates the induced isomorphism is rational.
-/

namespace ZilberPink.Coordinates.Variation

open Set EndHodge

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    {V W : Variation M r} {z : X} {e : RationalChange r}

theorem maps_algebraicMonodromy_of_intertwines
    (h : ∀ γ : Path (M.point z) (M.point z), e.l * (V.transportChange γ).l = (W.transportChange γ).l * e.l) :
    MapsTo e.act (V.algebraicMonodromy z) (W.algebraicMonodromy z) := by
  change matrixClosure (V.monodromyGroup z) ⊆ e.act ⁻¹' W.algebraicMonodromy z
  apply matrixClosure_le _ (e.rational_preimage (W.rational_algebraicMonodromy z))
  rintro _ ⟨γ, rfl⟩
  change e.l * (V.transportChange γ).l * e.v ∈ W.algebraicMonodromy z
  rw [h, mul_assoc, e.lv, mul_one]
  exact mem_matrixClosure _ ⟨γ,rfl⟩

private theorem cancel_matrix {p q k : ℕ} {D : Matrix (Fin p) (Fin q) ℂ}
    (hd : Function.Injective D.mulVec) {B C : Matrix (Fin q) (Fin k) ℂ}
    (he : D * B = D * C) : B = C :=
  Matrix.ext_iff_mulVec.mpr fun x => hd (by rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, he])

theorem exists_adjoint_change
    (h : ∀ γ : Path (M.point z) (M.point z), e.l * (V.transportChange γ).l = (W.transportChange γ).l * e.l)
    {D E : Matrix (Fin (r*r)) (Fin r) ℂ}
    (hd : Function.Injective D.mulVec) (he : Function.Injective E.mulVec)
    (hD : D.mulVecLin.range = V.monodromySpace z) (hE : E.mulVecLin.range = W.monodromySpace z)
    (hr : ∀ σ : ℂ ≃+* ℂ, D.map σ = D) (hs : ∀ σ : ℂ ≃+* ℂ, E.map σ = E) :
    ∃ f : RationalChange r, E * f.l = action e.l * D := by
  let A := action e.l * D
  have hm (v : Vec r) : A.mulVec v ∈ E.mulVecLin.range := by
    have hv : D.mulVec v ∈ V.monodromySpace z := by rw [← hD]; exact ⟨v,rfl⟩
    rw [hE]
    change unpack (A.mulVec v) ∈ lie (W.algebraicMonodromy z)
    unfold A
    rw [← Matrix.mulVec_mulVec, action, unpack_mulVec, Matrix.inv_eq_right_inv e.lv]
    exact e.maps_lie (maps_algebraicMonodromy_of_intertwines h) hv
  let L := LinearEquiv.ofInjective E.mulVecLin he
  let F := L.symm.toLinearMap.comp (A.mulVecLin.codRestrict E.mulVecLin.range hm)
  let B := LinearMap.toMatrix' F
  have hb : E * B = A := by
    apply Matrix.ext_iff_mulVec.mpr
    intro v
    rw [← Matrix.mulVec_mulVec, show B.mulVec v = F v from LinearMap.toMatrix'_mulVec _ _]
    exact congrArg Subtype.val (L.apply_symm_apply ⟨A.mulVec v, hm v⟩)
  have hi : Function.Injective B.mulVec := by
    intro v w hv
    have hh := congrArg E.mulVec hv
    simp only [Matrix.mulVec_mulVec, hb] at hh
    have hl : action e.v * A = D := by
      rw [show A = action e.l * D from rfl, ← Matrix.mul_assoc, ← action_mul, e.vl, action_one, Matrix.one_mul]
    exact hd (by simpa only [Matrix.mulVec_mulVec, hl] using congrArg (action e.v).mulVec hh)
  have hu : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp (Matrix.mulVec_injective_iff_isUnit.mp hi)
  have hf (σ : ℂ ≃+* ℂ) : B.map σ = B := by
    apply cancel_matrix he
    calc
      _ = (E * B).map σ := by rw [Matrix.map_mul, hs σ]
      _ = E * B := by rw [hb, show A = action e.l * D from rfl, Matrix.map_mul, hr σ,
        ← action_map σ e.det_left_ne_zero, e.map_l_aut σ]
  have hg (σ : ℂ ≃+* ℂ) : B⁻¹.map σ = B⁻¹ := by
    have hh : B⁻¹.map σ = (B.map σ)⁻¹ := EndHodge.map_inv σ.toRingHom hu.ne_zero
    rw [hh, hf]
  exact ⟨⟨B, B⁻¹, Matrix.mul_nonsing_inv _ hu, Matrix.nonsing_inv_mul _ hu,
    fun i j => rational_of_fixed (fun σ => congrFun (congrFun (hf σ) i) j),
    fun i j => rational_of_fixed (fun σ => congrFun (congrFun (hg σ) i) j)⟩, hb⟩

theorem intertwines_of_adjoint_change {f : RationalChange r}
    {D E : Matrix (Fin (r*r)) (Fin r) ℂ} (he : Function.Injective E.mulVec)
    (hf : E * f.l = action e.l * D)
    {A B : Mat r} (h : e.l * A = B * e.l) (ha : D * A = action A * D) (hb : E * B = action B * E) :
    f.l * A = B * f.l := by
  apply cancel_matrix he
  rw [← Matrix.mul_assoc, hf, Matrix.mul_assoc, ha, ← Matrix.mul_assoc, ← action_mul, h, action_mul,
    Matrix.mul_assoc, ← hf, ← Matrix.mul_assoc, ← hb, Matrix.mul_assoc]

end ZilberPink.Coordinates.Variation
