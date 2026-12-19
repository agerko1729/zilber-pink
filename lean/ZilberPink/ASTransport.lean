import ZilberPink.ASDiagonal

/-!
# Transported Hodge tori in subsystems of endomorphisms
-/

namespace ZilberPink.Coordinates.Variation

open EndHodge

variable {X : Type} [TopologicalSpace X] {n r s : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) {x z : X} (γ : Path (M.point x) (M.point z))

theorem transported_torus_eq (t : ℂ) :
    torusOperator V.weight V.label (V.transportedFrame γ).val t =
      (V.transportChange γ).l * torusOperator V.weight V.label (V.H x x) t * (V.transportChange γ).v := by
  change torusOperator _ _ ((V.transportChange γ).l * V.H x x) t = _
  simp only [torusOperator, Matrix.mul_inv_rev, Matrix.inv_eq_right_inv (V.transportChange γ).lv, mul_assoc]

theorem Subsystem.end_transported_torus {E : IntegralEmbedding (r * r) s} (D : V.endomorphisms.Subsystem E)
    {t : ℂ} (ht : t ≠ 0) :
    E.A * torusOperator 0 D.label (D.variation.transportedFrame γ).val t =
      action (torusOperator V.weight V.label (V.transportedFrame γ).val t) * E.A := by
  let W := D.variation
  have h := D.intertwine_transport γ
  have hi := D.intertwine_transport γ.symm
  rw [V.end_transport] at h hi
  simp only [transportChange_symm_l] at hi
  have hb : E.A * torusOperator W.weight W.label (W.H x x) t =
      action (torusOperator V.weight V.label (V.H x x) t) * E.A := by
    rw [action_torusOperator _ _ (V.polarized x x (V.covers x)).basis ht]
    exact D.compatible x x (V.covers x) t ht
  change E.A * torusOperator W.weight W.label _ t = _
  rw [W.transported_torus_eq, V.transported_torus_eq, action_mul, action_mul,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, h, Matrix.mul_assoc (action _), hb]
  simp only [Matrix.mul_assoc]
  rw [hi]

variable [IrreducibleSpace X] (hs : M.Smooth)

theorem based_transportedFrame :
    ((V.based hs z).transportedFrame γ).val = (V.transportedFrame γ).val := by
  change ((V.based hs z).transportChange γ).l * (V.based hs z).H x x = (V.transportChange γ).l * V.H x x
  rw [based_H, based, (V.originalLattice z).transportChange hs, ReferenceLattice.marking_self,
    ReferenceLattice.marking, show (V.originalLattice z).e = 1 from rfl, one_mul, one_mul,
    RationalChange.mul_l, RationalChange.inv_l, mul_assoc, ← mul_assoc (V.referenceTransport z x).v,
    (V.referenceTransport z x).vl, one_mul]

end ZilberPink.Coordinates.Variation
