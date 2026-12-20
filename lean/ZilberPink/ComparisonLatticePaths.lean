import ZilberPink.ComparisonLatticeTorus

/-!
# Propagating a polarized rational Hodge identification

No constancy of the initial pointwise identification is required.
At a point of maximal joint group dimension a single choice works
after simultaneous transport along every path to that point.
-/

namespace ZilberPink.Coordinates

variable {r : ℕ}

namespace RationalChange

variable {P Q R : Matrix (Fin r) (Fin r) ℚ} {c d : ℂ} {e f : RationalChange r}

def ScalesPairing (e : RationalChange r) (P Q : Matrix (Fin r) (Fin r) ℚ) (c : ℂ) : Prop :=
  ∀ v u, pairing Q (e.l.mulVec v) (e.l.mulVec u) = c * pairing P v u

theorem ScalesPairing.mul (h : e.ScalesPairing Q R c) (g : f.ScalesPairing P Q d) :
    (e*f).ScalesPairing P R (c*d) := by
  intro v u
  rw [mul_l,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,h,g,mul_assoc]

theorem ScalesPairing.inv (h : e.ScalesPairing P Q c) (hc : c ≠ 0) :
    e⁻¹.ScalesPairing Q P c⁻¹ := by
  intro v u
  apply (eq_inv_mul_iff_mul_eq₀ hc).mpr
  rw [inv_l,← h,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,e.lv,Matrix.one_mulVec,Matrix.one_mulVec]

theorem scalesPairing_one (h : ∀ v u, pairing Q (e.l.mulVec v) (e.l.mulVec u) = pairing P v u) :
    e.ScalesPairing P Q 1 := fun v u => (h v u).trans (one_mul _).symm

end RationalChange

namespace Variation

open RationalChange

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}
    (V W : Variation M r) {x z : X} {e : RationalChange r} {c : ℂ}

structure PathIsogeny (z : X) (e : RationalChange r) (c : ℂ) : Prop where
  weight : V.weight = W.weight
  nonzero : c ≠ 0
  scale : e.ScalesPairing (V.Q z) (W.Q z) c
  torus : ∀ x (γ : Path (M.point x) (M.point z)),
    e.TorusMatch V.weight V.label (V.transportedFrame γ).val W.weight W.label (W.transportedFrame γ).val

def PolarizedIsogenies : Prop :=
  V.weight = W.weight ∧ ∀ x, ∃ (e : RationalChange r) (c : ℂ), c ≠ 0 ∧ e.ScalesPairing (V.Q x) (W.Q x) c ∧
    e.TorusMatch V.weight V.label (V.H x x) W.weight W.label (W.H x x)

theorem torusMatch_transport (γ : Path (M.point x) (M.point z)) :
    (V.transportChange γ).TorusMatch V.weight V.label (V.H x x)
      V.weight V.label (V.transportedFrame γ).val :=
  (V.transportChange γ).torusMatch_mul _ _ (V.polarized x x (V.covers x)).basis

theorem scalesPairing_transport (γ : Path (M.point x) (M.point z)) :
    (V.transportChange γ).ScalesPairing (V.Q x) (V.Q z) 1 :=
  scalesPairing_one (V.transportChange_isometry γ)

variable {V W}

theorem PathIdentification.isogeny (h : V.PathIdentification W z e) : V.PathIsogeny W z e 1 :=
  ⟨h.weight,one_ne_zero,scalesPairing_one h.isometry,h.torus⟩

theorem PathIsogeny.inv (h : V.PathIsogeny W z e c) : W.PathIsogeny V z e⁻¹ c⁻¹ :=
  ⟨h.weight.symm,inv_ne_zero h.nonzero,h.scale.inv h.nonzero,fun y γ => (h.torus y γ).inv⟩

theorem PathIsogeny.along (h : V.PathIsogeny W z e c) (γ : Path (M.point x) (M.point z)) :
    let f := (W.transportChange γ)⁻¹ * e * V.transportChange γ
    f.ScalesPairing (V.Q x) (W.Q x) c ∧ f.TorusMatch V.weight V.label (V.H x x) W.weight W.label (W.H x x) := by
  refine ⟨?_,((W.torusMatch_transport γ).inv.mul (h.torus x γ)).mul (V.torusMatch_transport γ)⟩
  simpa only [inv_one,one_mul,mul_one] using
    (((W.scalesPairing_transport γ).inv one_ne_zero).mul h.scale).mul (V.scalesPairing_transport γ)

variable [IrreducibleSpace X]

theorem PolarizedIsogenies.path (h : V.PolarizedIsogenies W) (hs : M.Smooth) :
    ∃ z e c, V.PathIsogeny W z e c := by
  obtain ⟨z,_,hm⟩ := ((V.directSum W h.1).group_isGreatest (whole X)).1
  obtain ⟨e,c,hc,he,ht⟩ := h.2 z
  exact ⟨z,e,c,h.1,hc,he,fun _ γ _ hu => V.intertwines_transport_of_joint_max W h.1 hs hm e ht γ hu⟩

theorem PathIsogeny.dim_eq (h : V.PathIsogeny W z e c) (x : X) : V.dimPointLie x = W.dimPointLie x := by
  letI := M.pathConnected_points
  let γ := PathConnectedSpace.somePath (M.point x) (M.point z)
  exact (h.along γ).2.finrank_eq h.weight (V.polarized _ _ (V.covers x)).basis (W.polarized _ _ (W.covers x)).basis

theorem PathIsogeny.group_rank_eq (h : V.PathIsogeny W z e c) (Z : Subvariety X) : V.data.g Z = W.data.g Z := by
  have hv : IsGreatest (V.dimPointLie '' (Z : Set X)) (V.data.g Z) := V.group_isGreatest Z
  rw [show V.dimPointLie = W.dimPointLie from funext h.dim_eq] at hv
  exact hv.unique (W.group_isGreatest Z)

end Variation
end ZilberPink.Coordinates
