import ZilberPink.SpreadExact
import ZilberPink.AAGCurveBasepoint
import ZilberPink.FATransport

/-!
# Transport of a finite monodromy orbit to other fibers

A vertical loop in any fiber, moved back along an arbitrary
path to the distinguished point, lies in the kernel of projection.
Exactness realizes its action on the variation by an original
fiber loop. No local product or connectedness of the other
fibers is needed.
-/

namespace ZilberPink.Coordinates

open Set Path.Homotopic.Quotient
noncomputable section

namespace PointedSpread

variable {A : ModelObj} {z : A.X} (D : PointedSpread A z)
    (he : D.fiberLoops.range = D.baseLoops.ker)
    {r : ℕ} (W : Variation D.S.M r)

private theorem mapOfEq_one {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f : C(X,Y)} {x : X} {y : Y} (h : f x = y) {b : FundamentalGroup X x}
    (hb : FundamentalGroup.map f x b = 1) : FundamentalGroup.mapOfEq f h b = 1 := by
  subst y
  obtain ⟨η,hη⟩ := mk_surjective b.toPath
  change FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk η) = b at hη
  subst b
  rw [FundamentalGroup.mapOfEq_apply]
  exact hb

include he in
theorem transport_vertical {t : D.S.X} (γ : Path (D.S.M.point (D.i z)) (D.S.M.point t))
    (η : Path (D.S.M.point t) (D.S.M.point t))
    (hv : ∀ a, D.p (D.S.M.value (η a)) = D.p t) :
    (W.transportChange γ)⁻¹ * W.transportChange η * W.transportChange γ ∈
      (W.pullback D.regular_i).monodromyGroup z := by
  let b := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk η)
  have hb : FundamentalGroup.map D.regular.onPoints _ b = 1 := by
    change Path.Homotopic.Quotient.mk (η.map D.regular.onPoints.continuous) = Path.Homotopic.Quotient.mk (Path.refl _)
    congr 1
    exact Path.ext (funext fun a => congrArg D.T.M.point (hv a))
  let c := FundamentalGroup.fundamentalGroupMulEquivOfPath γ.symm b
  have hc : c ∈ D.fiberLoops.range := by
    rw [he]
    apply mapOfEq_one
    unfold c
    rw [PathCover.map_change_point, hb, map_one]
  obtain ⟨a,ha⟩ := hc
  obtain ⟨δ,hδ⟩ := mk_surjective a.toPath
  change FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ) = a at hδ
  subst a
  change Path.Homotopic.Quotient.mk (D.regular_i.onPath δ) = Path.Homotopic.Quotient.mk (γ.symm.symm.trans (η.trans γ.symm)) at ha
  rw [Path.symm_symm] at ha
  refine ⟨δ,?_⟩
  rw [W.pullback_transportChange, W.transportChange_homotopic (Path.Homotopic.Quotient.eq.mp ha),
    W.transportChange_trans_mul, W.transportChange_trans_mul, W.transportChange_symm]

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}
    {g : X → D.S.X} (hg : M.RegularInCharts D.S.M g) {w : X} {u : Vec r}

include he in
theorem finiteOrbit_vertical (hu : (W.pullback D.regular_i).FiniteMonodromyOrbit z u)
    (γ : Path (D.S.M.point (D.i z)) (D.S.M.point (g w))) (hv : ∀ a, D.p (g a) = D.p (g w)) :
    (W.pullback hg).FiniteMonodromyOrbit w ((W.transportChange γ).l.mulVec u) := by
  let e := W.transportChange γ
  refine (hu.image e.l.mulVec).subset ?_
  rintro _ ⟨_,⟨η,rfl⟩,rfl⟩
  let k := W.transportChange (hg.onPath η)
  have hk := D.transport_vertical he W γ (hg.onPath η) (fun a => hv (M.value (η a)))
  refine ⟨(e⁻¹ * k * e).l.mulVec u, ⟨_,hk,rfl⟩,?_⟩
  rw [W.pullback_transportChange]
  change e.l.mulVec ((e⁻¹ * k * e).l.mulVec u) = k.l.mulVec (e.l.mulVec u)
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← RationalChange.mul_l, ← RationalChange.mul_l,
    ← mul_assoc, mul_inv_cancel_left]

end PointedSpread

namespace Spread.Data

variable {A : ModelObj} {z : A.X} (D : Spread.Data A z) {r : ℕ}
    (W : Variation D.S.obj.M r) {u : Vec r}

theorem near_finiteOrbit (hu : (W.pullback D.incl_regular).FiniteMonodromyOrbit z u) :
    D.S.obj.M.Near (D.incl z) (fun t => ∃ h : t ∈ W.patch (D.incl z),
      ∀ (C : ModelObj) (g : C.X → D.S.obj.X) (hg : C.M.RegularInCharts D.S.obj.M g) (w : C.X),
        g w = t → (∀ a, D.p (g a) = D.p t) →
          (W.pullback hg).FiniteMonodromyOrbit w ((W.transition (W.covers t) h).l.mulVec u)) := by
  refine (W.open_connectedPatch D.S.obj.smooth _ _ (W.mem_connectedPatch (D.incl z))).mono ?_
  intro t ht
  refine ⟨W.connectedPatch_subset _ ht,?_⟩
  intro C g hg w hw hv
  subst t
  obtain ⟨γ,hγ⟩ := W.exists_transition_path (W.mem_connectedPatch (g w)) ht
  rw [← hγ]
  exact D.pointed.finiteOrbit_vertical D.exact_loops W hg hu γ hv

end Spread.Data
end
end ZilberPink.Coordinates
