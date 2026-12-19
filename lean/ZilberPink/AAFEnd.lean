import ZilberPink.ASTransport
import ZilberPink.NFFixedPart

/-!
# Hodge conjugates of an invariant endomorphism

Transport to one marking. At every point, applying the
Hodge torus to the invariant endomorphism gives exactly
the same conjugate as at the marked point.
-/

namespace ZilberPink.Coordinates.Variation

open Set EndHodge

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) {z x : X} (γ : Path (M.point x) (M.point z)) {t : ℂ}

theorem endFrame_eq : (V.endomorphisms.transportedFrame γ).val = action (V.transportedFrame γ).val := by
  change (V.endomorphisms.transportChange γ).l * action (V.H x x) =
    action ((V.transportChange γ).l * V.H x x)
  rw [V.end_transport, action_mul]

theorem endTorus_eq (ht : t ≠ 0) :
    torusOperator 0 (EndHodge.label V.label) (V.endomorphisms.transportedFrame γ).val t =
      action (torusOperator V.weight V.label (V.transportedFrame γ).val t) := by
  rw [V.endFrame_eq, action_torusOperator _ _ (V.transportedFrame γ).property ht]

theorem end_finite_of_commute {P : Mat r} (hp : ∀ e ∈ V.monodromyGroup z, e.l * P = P * e.l) :
    V.endomorphisms.FiniteMonodromyOrbit z (pack P) := by
  refine (finite_singleton (pack P)).subset ?_
  rintro _ ⟨_,⟨δ,rfl⟩,rfl⟩
  apply (unpackEquiv r).injective
  change unpack ((V.endomorphisms.transportChange δ).l.mulVec (pack P)) = unpack (pack P)
  rw [V.end_transport, action, unpack_mulVec, unpack_pack, hp _ ⟨δ,rfl⟩, mul_assoc,
    Matrix.inv_eq_right_inv (V.transportChange δ).lv, (V.transportChange δ).lv, mul_one]

theorem fixed_conjugate [IrreducibleSpace X] (hs : M.Smooth) {P : Mat r}
    (hp : ∀ e ∈ V.monodromyGroup z, e.l * P = P * e.l) (ht : t ≠ 0) :
    let A := torusOperator V.weight V.label (V.transportedFrame γ).val t
    let B := torusOperator V.weight V.label (V.H z z) t
    A * P * A⁻¹ = B * P * B⁻¹ := by
  have h := V.endomorphisms.transportedTorus_of_finiteOrbit_smooth hs (V.end_finite_of_commute hp) γ t
  change (torusOperator 0 (EndHodge.label V.label) (V.endomorphisms.transportedFrame γ).val t).mulVec (pack P) =
    (torusOperator 0 (EndHodge.label V.label) (action (V.H z z)) t).mulVec (pack P) at h
  rw [V.endTorus_eq γ ht, ← action_torusOperator V.weight _ (V.polarized z z (V.covers z)).basis ht] at h
  simpa only [action, unpack_mulVec, unpack_pack] using congrArg unpack h

end ZilberPink.Coordinates.Variation
