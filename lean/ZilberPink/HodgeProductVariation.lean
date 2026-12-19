import ZilberPink.HodgeProductFrame
import ZilberPink.ENVariation

/-!
# The tensor product of two integral variations

The local frames and integral transitions are Kronecker products.
Their weights add. The polarizations can vary with the marking.
-/

namespace ZilberPink.Coordinates

open Filter
open scoped Topology
variable {r s : ℕ}

namespace HodgeProduct

theorem intertwine {w : ℤ} {a : Fin r → ℤ} {Q R : Matrix (Fin r) (Fin r) ℚ}
    {B C : Mat r} (hB : Polarized w a Q B) (hC : Polarized w a R C) (e : RationalChange r)
    (he : ∀ p, e.l.mulVec '' piece a B p = piece a C p) (z : ℂ) :
    torusOperator w a C z * e.l = e.l * torusOperator w a B z := by
  have hr : e.l.map (starRingEnd ℂ) = e.l := by
    ext i j
    obtain ⟨q,hq⟩ := e.l_rat i j
    simp [← hq]
  exact intertwine_torusOperator hB hC hr (e.step_image hB.basis hC.basis he) z

theorem piece_transport {w : ℤ} {a : Fin r → ℤ} {B C T S : Mat r}
    (hB : B.det ≠ 0) (hC : C.det ≠ 0) (hl : S*T = 1) (hr : T*S = 1)
    (he : ∀ z : ℂ, z ≠ 0 → torusOperator w a C z * T = T * torusOperator w a B z) (p : ℤ) :
    T.mulVec '' piece a B p = piece a C p := by
  have h₁ : Function.LeftInverse S.mulVec T.mulVec := fun v => by
    rw [Matrix.mulVec_mulVec,hl,Matrix.one_mulVec]
  have h₂ : Function.RightInverse S.mulVec T.mulVec := fun v => by
    rw [Matrix.mulVec_mulVec,hr,Matrix.one_mulVec]
  ext v
  obtain ⟨u,rfl⟩ := h₂.surjective v
  rw [h₁.injective.mem_set_image,piece_iff w hB,piece_iff w hC]
  refine forall_congr' fun z => forall_congr' fun hz => ?_
  rw [Matrix.mulVec_mulVec,he z hz,← Matrix.mulVec_mulVec,← Matrix.mulVec_smul,h₁.injective.eq_iff]

end HodgeProduct

namespace Variation

open HodgeProduct

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (W : Variation M s)

private theorem combine_near {x : X} {P Q R : X → Prop} (hp : M.Near x P) (hq : M.Near x Q)
    (h : ∀ y, P y → Q y → R y) : M.Near x R := by
  obtain ⟨j,hj,U,hU,hu⟩ := hp
  obtain ⟨S,hS,hs⟩ := hq.in_chart hj
  exact ⟨j,hj,U ∩ S,inter_mem hU hS,fun y hy hm => h y (hu y hy hm.1) (hs y hy hm.2)⟩

noncomputable def tensorProduct : Variation M (r*s) where
  weight := V.weight + W.weight
  label := HodgeProduct.label V.label W.label
  patch i := V.patch i ∩ W.patch i
  covers i := ⟨V.covers i,W.covers i⟩
  openPatch i x hi := combine_near (V.openPatch i x hi.1) (W.openPatch i x hi.2) fun _ h k => ⟨h,k⟩
  change i j x := box (V.change i j x) (W.change i j x)
  id_change i x hi := by rw [V.id_change i x hi.1,W.id_change i x hi.2,box_one]
  cocycle i j k x hi hj hk := by
    rw [box_mul,V.cocycle i j k x hi.1 hj.1 hk.1,W.cocycle i j k x hi.2 hj.2 hk.2]
  locallyConstant i j x hi hj :=
    combine_near (V.locallyConstant i j x hi.1 hj.1) (W.locallyConstant i j x hi.2 hj.2)
      fun _ h k => congrArg₂ box h k
  Q i := box (V.Q i) (W.Q i)
  H i x := box (V.H i x) (W.H i x)
  polarized i x hi := HodgeProduct.polarized (V.polarized i x hi.1) (W.polarized i x hi.2)
  isometry i j x hi hj v u := by
    refine (pairing_isometry_iff _ _ _).mpr ?_ v u
    simp only [box_map,box_transpose,box_mul]
    rw [(pairing_isometry_iff _ _ _).mp (V.isometry i j x hi.1 hj.1),
      (pairing_isometry_iff _ _ _).mp (W.isometry i j x hi.2 hj.2)]
  compatibility i j x hi hj p := by
    let e := V.transition hi.1 hj.1
    let f := W.transition hi.2 hj.2
    have hA := V.polarized j x hj.1
    have hB := W.polarized j x hj.2
    have hC := V.polarized i x hi.1
    have hD := W.polarized i x hi.2
    rw [box_map]
    change (box e.l f.l).mulVec '' _ = _
    refine piece_transport (w:=V.weight+W.weight) (S:=box e.v f.v)
      (box_det_ne hA.basis hB.basis) (box_det_ne hC.basis hD.basis) ?_ ?_ ?_ p
    · rw [box_mul,e.vl,f.vl,box_one]
    · rw [box_mul,e.lv,f.lv,box_one]
    · intro z hz
      rw [torus_box _ _ _ _ hA.basis hB.basis hz,torus_box _ _ _ _ hC.basis hD.basis hz,box_mul,box_mul,
        intertwine hA hC e (V.compatibility i j x hi.1 hj.1),intertwine hB hD f (W.compatibility i j x hi.2 hj.2)]
  transversality i d f hf hi := by
    obtain ⟨A,hA⟩ := V.transversality i d f hf (hi.mono fun _ h => h.1)
    obtain ⟨B,hB⟩ := W.transversality i d f hf (hi.mono fun _ h => h.2)
    exact ⟨fun t => box (A t) (B t),HodgeProduct.horizontalFrame hA hB
      (hi.mono fun _ h => (V.polarized _ _ h.1).basis) (hi.mono fun _ h => (W.polarized _ _ h.2).basis)⟩

@[simp] theorem tensorProduct_weight : (V.tensorProduct W).weight = V.weight+W.weight := rfl

end Variation
end ZilberPink.Coordinates
