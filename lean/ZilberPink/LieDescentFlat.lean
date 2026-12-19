import ZilberPink.ACRMoving

/-!
# An automorphism of a moving Lie system

The local marking condition implies commutation with actual
loop transport. The only flat complex Lie automorphism of
the moving system is the identity.
-/

namespace ZilberPink.Coordinates.Variation

open Filter Set unitInterval
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {x y : X}

theorem transport_end_of_local {F : X → Mat r}
    (h : ∀ x, M.Near x (fun y => ∀ hy : y ∈ V.patch x,
      F x * (V.transition hy (V.covers y)).l = (V.transition hy (V.covers y)).l * F y))
    (γ : Path (M.point x) (M.point y)) : F y * (V.transportChange γ).l = (V.transportChange γ).l * F x := by
  let a := fun t : I => M.value (γ t)
  let K := fun t : I => ((V.transportAlong γ t)⁻¹).l * F (a t) * (V.transportAlong γ t).l
  have hc : IsLocallyConstant K := by
    refine (IsLocallyConstant.iff_eventually_eq K).mpr fun t => ?_
    have ha : ∀ᶠ u in 𝓝 t, ∀ hy : a u ∈ V.patch (a t),
        F (a t) * (V.transition hy (V.covers _)).l = (V.transition hy (V.covers _)).l * F (a u) :=
      γ.continuous.continuousAt.eventually
        ((M.eventually_point_iff (a t) (fun z => ∀ hy : M.value z ∈ V.patch (a t),
          F (a t) * (V.transition hy (V.covers _)).l = (V.transition hy (V.covers _)).l * F (M.value z))).mpr (h _))
    filter_upwards [V.transportAlong_near γ t,ha] with u hv he
    obtain ⟨hv,hh⟩ := hv
    change V.transition hv _ * V.transportAlong γ u = V.transportAlong γ t at hh
    unfold K
    rw [← hh,mul_inv_rev,RationalChange.mul_l,RationalChange.mul_l]
    simp only [mul_assoc]
    rw [← mul_assoc (F (a t)),he hv,mul_assoc,← mul_assoc ((V.transition hv _)⁻¹).l,
      ← RationalChange.mul_l,inv_mul_cancel,RationalChange.one_l,one_mul]
  have h₀ : RationalChange.ofLattice (LinearEquiv.refl ℤ (Fin r → ℤ)) = 1 := by
    apply RationalChange.eq_of_left_eq
    simp [RationalChange.ofLattice,LinearMap.toMatrix'_id]
  have he : (V.transportChange γ).v * F y * (V.transportChange γ).l = F x := by
    simpa only [K,a,Path.source,Path.target,ProjectiveModel.value_point,transportAlong_one,
      transportAlong_zero,h₀,inv_one,RationalChange.inv_l,RationalChange.one_l,
      show (1 : RationalChange r).v = 1 from rfl,one_mul,mul_one] using hc.apply_eq_of_preconnectedSpace 1 0
  rw [← he,← mul_assoc,← mul_assoc,(V.transportChange γ).lv,one_mul]

namespace MonodromySplit

variable [IrreducibleSpace X] {hs : M.Smooth} {z : X} (D : V.MonodromySplit hs z)

theorem eq_one_of_local_bracket {F : X → Mat D.s} (hd : ∀ x, (F x).det ≠ 0)
    (hf : ∀ x, M.Near x (fun y => ∀ hy : y ∈ D.moving.variation.patch x,
      F x * (D.moving.variation.transition hy (D.moving.variation.covers y)).l =
        (D.moving.variation.transition hy (D.moving.variation.covers y)).l * F y))
    (hb : ∀ x u v, (F x).mulVec (D.E.br ℂ u v) = D.E.br ℂ ((F x).mulVec u) ((F x).mulVec v)) :
    ∀ x, F x = 1 := by
  have hu x := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (hd x))
  let e := fun x => LinearEquiv.ofBijective (F x).mulVecLin
    ⟨Matrix.mulVec_injective_of_isUnit (hu x),Matrix.mulVec_surjective_iff_isUnit.mpr (hu x)⟩
  have ha : D.LieComparison D e := by
    refine ⟨?_,hb⟩
    intro x y γ v
    change (F y).mulVec _ = (D.moving.variation.transportChange γ).l.mulVec ((F x).mulVec v)
    rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,transport_end_of_local hf γ]
  have hi : D.LieComparison D (fun _ => LinearEquiv.refl ℂ (Vec D.s)) := ⟨fun _ _ => rfl,fun _ _ _ => rfl⟩
  have he := LieComparison.unique D D ha hi
  intro x
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  rw [Matrix.one_mulVec]
  exact DFunLike.congr_fun (congrFun he x) v

end MonodromySplit
end ZilberPink.Coordinates.Variation
