import ZilberPink.MTDirectProjection
import ZilberPink.MOTransport
import ZilberPink.AVBased

/-!
# Joint path transport

The two summands use the same path, including when the
markings are transported to a reference fiber.
-/

namespace ZilberPink.Coordinates.Variation

open Set Filter unitInterval HodgeSum
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n r s : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (W : Variation M s) (hw : V.weight = W.weight) {x y : X}

private theorem ofLattice_identity (r : ℕ) :
    RationalChange.ofLattice (LinearEquiv.refl ℤ (Fin r → ℤ)) = 1 := by
  apply RationalChange.eq_of_left_eq
  simp [RationalChange.ofLattice, LinearMap.toMatrix'_id]

theorem directSum_transport (γ : Path (M.point x) (M.point y)) :
    ((V.directSum W hw).transportChange γ).l = block (V.transportChange γ).l (W.transportChange γ).l := by
  let U := V.directSum W hw
  let K := fun t : I => ((U.transportAlong γ t)⁻¹).l * block (V.transportAlong γ t).l (W.transportAlong γ t).l
  have hc : IsLocallyConstant K := by
    refine (IsLocallyConstant.iff_eventually_eq K).mpr fun t => ?_
    filter_upwards [V.transportAlong_near γ t, U.transportAlong_near γ t,
      W.transportAlong_near γ t] with u hv hw hr
    obtain ⟨hv, he⟩ := hv
    obtain ⟨hw, hf⟩ := hw
    obtain ⟨hr, hg⟩ := hr
    change W.transition hr _ * W.transportAlong γ u = W.transportAlong γ t at hg
    have hh : (U.transition hw (U.covers _)).l =
        block (V.transition hv (V.covers _)).l (W.transition hr (W.covers _)).l :=
      block_map _ _ (Int.castRingHom ℂ)
    change V.transition hv _ * V.transportAlong γ u = V.transportAlong γ t at he
    change U.transition hw _ * U.transportAlong γ u = U.transportAlong γ t at hf
    unfold K
    rw [← he, ← hf, ← hg, mul_inv_rev, RationalChange.mul_l, RationalChange.mul_l, RationalChange.mul_l,
      ← block_mul, ← hh, mul_assoc,
      ← mul_assoc ((U.transition hw _)⁻¹).l, ← RationalChange.mul_l, inv_mul_cancel,
      RationalChange.one_l, one_mul]
  have he : (U.transportChange γ).v * block (V.transportChange γ).l (W.transportChange γ).l = 1 := by
    simpa only [K, transportAlong_one, transportAlong_zero, ofLattice_identity, inv_one,
      RationalChange.inv_l, RationalChange.one_l, show (1 : RationalChange (r+s)).v = 1 from rfl,
      block_one, one_mul] using hc.apply_eq_of_preconnectedSpace 1 0
  change (U.transportChange γ).l = _
  rw [← mul_one (U.transportChange γ).l, ← he, ← mul_assoc, (U.transportChange γ).lv, one_mul]

variable [IrreducibleSpace X]

theorem directSum_referenceTransport (z i : X) :
    ((V.directSum W hw).referenceTransport z i).l = block (V.referenceTransport z i).l (W.referenceTransport z i).l := by
  classical
  by_cases hi : i = z
  · simp [hi, block_one]
  simp only [referenceTransport, if_neg hi, directSum_transport]

theorem directSum_based_H (hs : M.Smooth) (z i x : X) :
    ((V.directSum W hw).based hs z).H i x = block ((V.based hs z).H i x) ((W.based hs z).H i x) := by
  rw [based_H, based_H, based_H, directSum_referenceTransport, ← block_mul]
  rfl

end ZilberPink.Coordinates.Variation
