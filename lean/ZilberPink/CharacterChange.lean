import ZilberPink.ZVTransport

/-!
# Pointed changes of punctured planes

The basepoint is part of each plane. The induced
isomorphism maps loops by composition, with endpoints
identified using the stated basepoint equality.
-/

namespace ZilberPink.Energy.Characters

open Set PathCover Cut Hermitian

structure Plane where
  P : Finset ℂ
  w : punctured P

abbrev Plane.G (X : Plane) := FundamentalGroup (punctured X.P) X.w

noncomputable abbrev Plane.cover (X : Plane) := puncturedCover X.P X.w

structure Change (X Y : Plane) where
  map : ℂ ≃ₜ ℂ
  image : map '' punctured X.P = punctured Y.P
  center : map X.w = Y.w.val

namespace Change

noncomputable section

variable {X Y Z : Plane}

def refl (X : Plane) : Change X X where
  map := Homeomorph.refl ℂ
  image := image_id _
  center := rfl

def trans (e : Change X Y) (f : Change Y Z) : Change X Z where
  map := e.map.trans f.map
  image := by
    change (f.map ∘ e.map) '' punctured X.P = _
    rw [image_comp,e.image,f.image]
  center := (congrArg f.map e.center).trans f.center

def symm (e : Change X Y) : Change Y X where
  map := e.map.symm
  image := by
    rw [← e.image,← image_comp,show e.map.symm ∘ e.map = id from funext e.map.symm_apply_apply,image_id]
  center := by rw [← e.center,e.map.symm_apply_apply]

def Small (e : Change X Y) : Prop :=
  Differentiable ℝ (e.map : ℂ → ℂ) ∧ ∀ z, ‖fderiv ℝ e.map z - ContinuousLinearMap.id ℝ ℂ‖ ≤ 1/16

@[simp] theorem small_refl (X : Plane) : (refl X).Small := by
  refine ⟨differentiable_id,fun x => ?_⟩
  change ‖fderiv ℝ id x - ContinuousLinearMap.id ℝ ℂ‖ ≤ 1/16
  rw [fderiv_id,sub_self,norm_zero]
  norm_num

variable (e : Change X Y)

def restrict : punctured X.P ≃ₜ punctured Y.P := planeEquiv e.map e.image

theorem restrict_center : e.restrict X.w = Y.w := Subtype.ext e.center

def onPath (γ : Path X.w X.w) : Path Y.w Y.w :=
  (γ.map e.restrict.continuous).cast e.restrict_center.symm e.restrict_center.symm

private def based {P Q : Finset ℂ} (k : ℂ ≃ₜ ℂ) (hi : k '' punctured P = punctured Q)
    (x : punctured P) (y : punctured Q) (h : planeEquiv k hi x = y) :
    FundamentalGroup (punctured P) x ≃* FundamentalGroup (punctured Q) y :=
  h ▸ planeLoops k hi x

def loops : X.G ≃* Y.G := based e.map e.image X.w Y.w e.restrict_center

private theorem based_apply {P Q : Finset ℂ} (k : ℂ ≃ₜ ℂ) (hi : k '' punctured P = punctured Q)
    (x : punctured P) (y : punctured Q) (h : planeEquiv k hi x = y) (γ : Path x x) :
    based k hi x y h (.fromPath (.mk γ)) =
      .fromPath (.mk ((γ.map (planeEquiv k hi).continuous).cast h.symm h.symm)) := by
  subst y
  rfl

theorem loops_apply (γ : Path X.w X.w) :
    e.loops (.fromPath (.mk γ)) = .fromPath (.mk (e.onPath γ)) :=
  based_apply e.map e.image X.w Y.w e.restrict_center γ

theorem loops_mapOfEq :
    e.loops.toMonoidHom = FundamentalGroup.mapOfEq ⟨e.restrict,e.restrict.continuous⟩ e.restrict_center := by
  apply MonoidHom.ext
  intro a
  obtain ⟨γ,hγ⟩ := Path.Homotopic.Quotient.mk_surjective a.toPath
  change FundamentalGroup.fromPath (.mk γ) = a at hγ
  change e.loops a = _
  rw [← hγ,loops_apply,FundamentalGroup.mapOfEq_apply]
  rfl

theorem loops_ext {u v : X.G ≃* Y.G}
    (h : ∀ γ : Path X.w X.w, u (.fromPath (.mk γ)) = v (.fromPath (.mk γ))) : u = v := by
  apply MulEquiv.ext
  intro a
  obtain ⟨γ,hγ⟩ := Path.Homotopic.Quotient.mk_surjective a.toPath
  change FundamentalGroup.fromPath (.mk γ) = a at hγ
  rw [← hγ,h]

@[simp] theorem loops_refl (X : Plane) : (refl X).loops = MulEquiv.refl X.G := by
  apply loops_ext
  intro γ
  rw [loops_apply]
  rfl

@[simp] theorem loops_trans (f : Change Y Z) : (e.trans f).loops = e.loops.trans f.loops := by
  apply loops_ext
  intro γ
  rw [MulEquiv.trans_apply,loops_apply,loops_apply,loops_apply]
  rfl

@[simp] theorem loops_symm : e.symm.loops = e.loops.symm := by
  apply loops_ext
  intro γ
  apply e.loops.injective
  rw [MulEquiv.apply_symm_apply,loops_apply,loops_apply]
  have he : e.onPath (e.symm.onPath γ) = γ := by
    apply Path.ext
    funext t
    exact Subtype.ext (e.map.apply_symm_apply (γ t).val)
  rw [he]

private theorem based_wholeValues {P Q : Finset ℂ} (k : ℂ ≃ₜ ℂ) (hi : k '' punctured P = punctured Q)
    (x : punctured P) (y : punctured Q) (h : planeEquiv k hi x = y)
    {r : ℕ} (ρ : FundamentalGroup (punctured P) x →* Mat r) :
    wholeValues (moveCover (puncturedCover P x) k) ρ =
      wholeValues (puncturedCover Q y) (ρ.comp (based k hi x y h).symm.toMonoidHom) := by
  subst y
  exact wholeValues_moveRep k hi x ρ

theorem wholeValues_moveCover {r : ℕ} (ρ : X.G →* Mat r) :
    wholeValues (moveCover X.cover e.map) ρ = wholeValues Y.cover (ρ.comp e.loops.symm.toMonoidHom) :=
  based_wholeValues e.map e.image X.w Y.w e.restrict_center ρ

theorem wholeEnergy_moveCover {r : ℕ} (ρ : X.G →* Mat r) :
    wholeEnergy (moveCover X.cover e.map) ρ = wholeEnergy Y.cover (ρ.comp e.loops.symm.toMonoidHom) :=
  congrArg sInf (e.wholeValues_moveCover ρ)

end
end Change
end ZilberPink.Energy.Characters
