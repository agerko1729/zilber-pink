import ZilberPink.BKUAnchorPower
import ZilberPink.SlopeMonodromyExact
import ZilberPink.SlopeMonodromyOptimal

/-!
# Orbit dimensions of powers of an irreducible input

The first factor contributes the full orbit dimension. Every
subsequent factor contributes the moving slope. Taking the
arithmetic envelope changes only the initial term.
-/

namespace ZilberPink.Coordinates.OwnEnvelope

open Set ModelObj WeightedVariation JointGrowth
noncomputable section

variable {B : ModelObj} {w : ℤ} (W : WeightedVariation B.M w)

private theorem represents_samples {r : ℕ} (V : Variation B.M r) (L : List B.X)
    (h : ∀ x ∈ L, V.LocalHodgeRepresentation (W.freeze x).V) :
    V.LocalHodgeRepresentation (samples W L).V := by
  induction L with
  | nil => exact representation_empty _ _
  | cons x L ih =>
    exact representation_pair (ih fun y hy => h y (List.mem_cons_of_mem _ hy)) (h x List.mem_cons_self)

theorem joint_point_size (n : ℕ) (x : (origin.power B n).X) :
    (origin.joint B W n).V.pointOrbitRank x = size W (origin.pack B n x).2 := by
  let h := B.M.regular_const (origin.power B n).M x
  let L := (origin.pack B n x).2
  have he : pullback h (origin.joint B W n) = sum (L.map W.freeze) := by
    unfold ModelObj.joint
    rw [pullback_sum]
    apply congrArg sum
    unfold L ModelObj.slotList
    rw [origin.pack_slots, List.ofFn_eq_map, List.map_map, List.map_map]
    rfl
  let t := Classical.arbitrary B.X
  have ht : (origin.joint B W n).V.pointOrbitRank x = (sum (L.map W.freeze)).V.pointOrbitRank t := by
    rw [← he]
    rfl
  change _ = size W L
  rw [ht, size_eq W L t, ← Variation.domain_point, ← Variation.domain_point]
  apply le_antisymm
  · apply Variation.LocalHodgeRepresentation.orbit_le
    apply representation_sum
    rintro _ hU
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hU
    exact samples_mem W L hy
  apply Variation.LocalHodgeRepresentation.orbit_le
  apply represents_samples
  exact fun y hy => (quotient_of_mem (List.mem_map.mpr ⟨y, hy, rfl⟩)).representation

theorem mem_power_pack (Y : Subvariety B.X) (n : ℕ) (x : (origin.power B n).X) :
    x ∈ (PointExcess.power Y n : Set (origin.power B n).X) ↔
      ∀ y ∈ (origin.pack B n x).2, y ∈ (Y : Set B.X) := by
  rw [mem_power, origin.pack_slots]
  simp only [List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff]

theorem domain_power_succ (Y : Subvariety B.X) (n : ℕ) :
    (origin.joint B W (n+1)).V.data.a (PointExcess.power Y (n+1)) =
      W.V.data.a Y + (n : ℤ) * slope W Y := by
  rw [← maximum_exact]
  have ht := (origin.joint B W (n+1)).V.domain_isGreatest (PointExcess.power Y (n+1))
  have hm := maximum_spec W Y Y.isIrreducible.1 (n+1)
  apply le_antisymm
  · obtain ⟨x, hx, he⟩ := ht.1
    exact hm.2 ⟨_, origin.pack_length B _ x, (mem_power_pack Y _ x).mp hx, (joint_point_size W _ x).symm.trans he⟩
  obtain ⟨L, hl, hL, he⟩ := hm.1
  obtain ⟨x, hx⟩ := origin.exists_pack B (n+1) (Classical.arbitrary origin.X, L) hl
  refine ht.2 ⟨x, (mem_power_pack Y _ x).mpr ?_, ?_⟩
  · rwa [hx]
  rw [joint_point_size, hx]
  exact he

theorem domain_envelope_power_succ (hb : B.M.StableOverAlgebraics) (W : WeightedVariation B.M w)
    (Y : Subvariety B.X) (n : ℕ) :
    (origin.joint B W (n+1)).V.data.a
      ((origin.power_stable B origin_stable hb (n+1)).envelope (PointExcess.power Y (n+1))) =
      W.V.data.a (hb.envelope Y) + (n : ℤ) * slope W Y := by
  have h := power_eq hb W Y (n+1) (Nat.succ_pos _)
  unfold Variation.envelopeGain at h
  rw [domain_power_succ] at h
  omega

end
end ZilberPink.Coordinates.OwnEnvelope
