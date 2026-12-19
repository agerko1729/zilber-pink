import ZilberPink.RemarkingTransport
import ZilberPink.TwistVariation
import ZilberPink.ENVariation

/-!
# Compatibility of tensor constructions with path transport

A multiplicative formula valid in the overlaps holds along
every lifted path. We compare the partial transports in
the preferred markings at each time.
-/

namespace ZilberPink.Coordinates.Variation

open Set Filter unitInterval
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n r s : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) {x y : X}

private theorem ofLattice_identity (r : ℕ) :
    RationalChange.ofLattice (LinearEquiv.refl ℤ (Fin r → ℤ)) = 1 := by
  apply RationalChange.eq_of_left_eq
  simp [RationalChange.ofLattice, LinearMap.toMatrix'_id]

theorem transport_rep (W : Variation M s) (F : Mat r → Mat s) (ho : F 1 = 1)
    (hm : ∀ A B, F (A * B) = F A * F B)
    (ht : ∀ i j z (hi : z ∈ V.patch i) (hj : z ∈ V.patch j)
      (hu : z ∈ W.patch i) (hv : z ∈ W.patch j), (W.transition hu hv).l = F (V.transition hi hj).l)
    (γ : Path (M.point x) (M.point y)) :
    (W.transportChange γ).l = F (V.transportChange γ).l := by
  let K := fun t : I => ((W.transportAlong γ t)⁻¹).l * F (V.transportAlong γ t).l
  have hc : IsLocallyConstant K := by
    refine (IsLocallyConstant.iff_eventually_eq K).mpr fun t => ?_
    filter_upwards [V.transportAlong_near γ t, W.transportAlong_near γ t] with u hv hw
    obtain ⟨hv, he⟩ := hv
    obtain ⟨hw, hf⟩ := hw
    have hh := ht _ _ _ hv (V.covers _) hw (W.covers _)
    change V.transition hv _ * V.transportAlong γ u = V.transportAlong γ t at he
    change W.transition hw _ * W.transportAlong γ u = W.transportAlong γ t at hf
    unfold K
    rw [← he, ← hf, mul_inv_rev, RationalChange.mul_l, RationalChange.mul_l, hm, ← hh, mul_assoc,
      ← mul_assoc ((W.transition hw _)⁻¹).l, ← RationalChange.mul_l, inv_mul_cancel,
      RationalChange.one_l, one_mul]
  have he : (W.transportChange γ).v * F (V.transportChange γ).l = 1 := by
    simpa only [K, transportAlong_one, transportAlong_zero, ofLattice_identity, inv_one,
      RationalChange.inv_l, RationalChange.one_l, show (1 : RationalChange s).v = 1 from rfl, ho, one_mul] using hc.apply_eq_of_preconnectedSpace 1 0
  rw [← mul_one (W.transportChange γ).l, ← he, ← mul_assoc, (W.transportChange γ).lv, one_mul]

theorem tensor_transport (m k : ℕ) (γ : Path (M.point x) (M.point y)) :
    ((V.tensorVariation m k).transportChange γ).l = Twist.rep m k V.weight (V.transportChange γ).l := by
  refine V.transport_rep (V.tensorVariation m k) _ (Twist.rep_one m k _) (Twist.rep_mul m k _) ?_ γ
  intro i j z _ _ _ _
  exact Twist.map_liftRep m k V.weight (Int.castRingHom ℂ) (V.change i j z)

theorem end_transport (γ : Path (M.point x) (M.point y)) :
    (V.endomorphisms.transportChange γ).l = EndHodge.action (V.transportChange γ).l :=
  V.transport_rep V.endomorphisms _ EndHodge.action_one EndHodge.action_mul
    (fun _ _ _ hi hj _ _ => V.endomorphism_change hi hj) γ

end ZilberPink.Coordinates.Variation
