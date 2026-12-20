import ZilberPink.BKUAnchorGraphFinite
import ZilberPink.BKUAnchorGraphSpace
import ZilberPink.BKUAnchorSpreadOpen

/-!
# A rational graph joining a smooth source to a limiting fiber

The rational space of finite-orbit vectors is stable under the
Hodge torus. Transport it along paths in the smooth source,
then change to the marking of a point in the classical closure
of the image. On that space one integral isometry recurs arbitrarily
near the point. Continuity gives the torus identity there even
when the point has no lift to the smooth source.
-/

namespace ZilberPink.Coordinates.Variation

open Matrix Set Filter
open scoped Topology
noncomputable section

variable {A B : ModelObj} {r : ℕ} (W : Variation B.M r) {x t : B.X}

private theorem anchor_torus_transition (h : t ∈ W.patch x) (z : ℂ) (v : Vec r) :
    let e := W.transition h (W.covers t)
    e.l.mulVec ((torusOperator W.weight W.label (W.H t t) z).mulVec v) =
      (torusOperator W.weight W.label (W.H x t) z).mulVec (e.l.mulVec v) := by
  let e := W.transition h (W.covers t)
  have he : e.l.map (starRingEnd ℂ) = e.l := by
    ext i j
    obtain ⟨q,hq⟩ := e.l_rat i j
    simp [←hq]
  have hc := intertwine_torusOperator (W.polarized t t (W.covers t)) (W.polarized x t h)
    he (W.transition_step h (W.covers t)) z
  dsimp only
  rw [mulVec_mulVec, mulVec_mulVec, hc]

/-- One integral isometry intertwines the two torus actions on
the entire subspace of vectors with finite orbit on the source. -/
theorem exists_anchor_isometry {f : A.X → B.X} (hf : A.M.RegularInCharts B.M f) (y : A.X)
    (hx : B.M.point x ∈ closure (range (B.M.point ∘ f))) :
    ∃ e : RationalChange r, e.integral ∧
      (∀ v u, pairing (W.Q x) (e.l.mulVec v) (e.l.mulVec u) = pairing (W.Q (f y)) v u) ∧
      ∀ v ∈ (W.pullback hf).finiteOrbitSpace y, ∀ z : ℂ,
        e.l.mulVec ((torusOperator W.weight W.label (W.H (f y) (f y)) z).mulVec v) =
          (torusOperator W.weight W.label (W.H x x) z).mulVec (e.l.mulVec v) := by
  let V := W.pullback hf
  let R := V.finiteOrbitSpace y
  let T := fun i a z => torusOperator W.weight W.label (W.H i a) z
  let H := fun (b : B.X) (e : RationalChange r) =>
    (∀ v u, pairing (W.Q x) (e.l.mulVec v) (e.l.mulVec u) = pairing (W.Q (f y)) v u) ∧
      ∀ v ∈ R, ∀ z : ℂ, e.l.mulVec ((T (f y) (f y) z).mulVec v) = (T x b z).mulVec (e.l.mulVec v)
  have ha : ∃ᶠ b in 𝓝 (B.M.point x), ∃ e : RationalChange r, e.integral ∧ H (B.M.value b) e ∧
      ∀ v ∈ R, (W.anchorNorm x (B.M.value b) 0 (e.l.mulVec v)).1 = (W.anchorNorm (f y) (f y) 0 v).1 := by
    have hm : ∀ᶠ b in 𝓝 (B.M.point x), B.M.value b ∈ W.patch x :=
      (B.M.eventually_point_iff _ _).mpr (W.openPatch _ _ (W.covers x))
    refine ((mem_closure_iff_frequently.mp hx).and_eventually hm).mono ?_
    rintro b ⟨⟨a,rfl⟩,hb⟩
    change f a ∈ W.patch x at hb
    letI := A.M.pathConnected_points
    let γ := PathConnectedSpace.somePath (A.M.point y) (A.M.point a)
    let d := V.transportChange γ
    let e := W.transition hb (W.covers (f a))
    have he (v : Vec r) : (e*d).l.mulVec v = e.l.mulVec (d.l.mulVec v) := by
      rw [RationalChange.mul_l, mulVec_mulVec]
    have hi : (e*d).integral :=
      RationalChange.integral_comp (W.transition_integral hb (W.covers _)) (V.transportChange_integral γ)
    refine ⟨e*d, hi, ⟨?_,?_⟩,?_⟩
    · intro v u
      rw [he,he]
      exact (W.isometry _ _ _ hb (W.covers _) _ _).trans (V.transportChange_isometry γ v u)
    · intro v hv z
      have hk : d.l.mulVec ((T (f y) (f y) z).mulVec v) = (T (f a) (f a) z).mulVec (d.l.mulVec v) :=
        V.transport_torusOperator_smooth A.smooth hv γ z
      rw [he,he,hk]
      exact W.anchor_torus_transition hb z _
    intro v hv
    rw [he]
    exact congrArg Prod.fst ((W.anchorNorm_transition hb (W.covers (f a)) 0 _).trans
      (V.anchorNorm_transport A.smooth hv γ 0))
  obtain ⟨d,hi,⟨_,hd⟩,hh⟩ := W.frequently_same_restriction (V.rational_finiteOrbitSpace y) ha
  refine ⟨d,hi,hd.1,?_⟩
  intro v hv z
  have hu : (T (f y) (f y) z).mulVec v ∈ R := V.torus_finiteOrbitSpace y A.smooth z hv
  have ht : ContinuousAt (fun b => (T x (B.M.value b) z).mulVec (d.l.mulVec v)) (B.M.point x) :=
    FixedPart.continuousAt_mulVec (continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j =>
      W.continuousAt_torusOperator B.smooth (W.covers x) z i j) continuousAt_const
  by_contra hn
  obtain ⟨b,⟨c,hc,hce⟩,hb⟩ := (hh.and_eventually (ht.eventually_ne (Ne.symm hn))).exists
  apply hb
  have h := hc.2 v hv z
  rw [hce _ hu, hce v hv] at h
  exact h.symm

/-- The smooth piece need not contain the anchor. -/
theorem exists_anchor_graph {Y : Subvariety B.X} (hx : x ∈ (Y : Set B.X))
    (P : SmoothPiece B Y) (y : P.B.X) {u : Vec r} (hu : (W.pullback P.regular).FiniteMonodromyOrbit y u) :
    ∃ (R : Submodule ℂ (Vec r)) (e : RationalChange r),
      (∀ (σ : ℂ ≃+* ℂ) v, v ∈ R → σ ∘ v ∈ R) ∧ u ∈ R ∧ ∀ v ∈ R, ∀ z : ℂ,
        (torusOperator W.weight W.label (W.H (P.val y) (P.val y)) z).mulVec v ∈ R ∧
        e.l.mulVec ((torusOperator W.weight W.label (W.H (P.val y) (P.val y)) z).mulVec v) =
          (torusOperator W.weight W.label (W.H x x) z).mulVec (e.l.mulVec v) := by
  let V := W.pullback P.regular
  obtain ⟨e,_,_,he⟩ := W.exists_anchor_isometry P.regular y (AnchorSpread.mem_closure_range P hx)
  exact ⟨V.finiteOrbitSpace y, e, V.rational_finiteOrbitSpace y, hu,
    fun v hv z => ⟨V.torus_finiteOrbitSpace y P.B.smooth z hv, he v hv z⟩⟩

end
end ZilberPink.Coordinates.Variation
