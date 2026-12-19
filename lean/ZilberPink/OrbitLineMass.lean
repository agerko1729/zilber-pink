import ZilberPink.PacketCurveEstimates
import ZilberPink.DiskMomentsPoint

/-!
# Marking the target lift and comparing packet masses
-/

namespace ZilberPink.Precision.LineApprox.LocalPacket.Cluster.Curve

open Separation Coordinates
noncomputable section

variable {E : CoeffField} {q b : ℕ} {S : Finset ℂ} {V : ℂ → Set (Vec q)}
    {z : ℂ} {x : Vec q} {H K : ℝ}

theorem Bounds.point (h : Bounds E z x S V b H K) (hK : 0 ≤ K) :
    ∃ A : DiskMoments.Point E q, A.val = x ∧
      ∀ (F : CoeffField) [NumberField F] (hF : A.field ≤ F) (T : Set (Vec q)),
        (∀ t ∈ S, (V t ∩ T).Nonempty) → 0 < A.mass hF T ∧ H ≤ b * K * A.mass hF T := by
  classical
  obtain ⟨J,hJ,hE,hz,hx,hm⟩ := h
  let A : DiskMoments.Point E q := ⟨J,hJ,hE,fun i => ⟨x i,hx i⟩⟩
  refine ⟨A,rfl,fun F _ hF T hT => ?_⟩
  let y (t : ℂ) := if h : t ∈ S then (hT t h).choose else x
  have hy (t : ℂ) (ht : t ∈ S) : y t ∈ V t ∩ T := by
    rw [show y t = (hT t ht).choose from dif_pos ht]
    exact (hT t ht).choose_spec
  obtain ⟨hp,hb⟩ := hm F hF y (fun t ht => (hy t ht).1)
  have hu : packet E F z x S y ⊆ DiskMoments.packet (IntermediateField.inclusion (A.level.trans hF)).toRingHom (A.extend hF) T := by
    rintro σ ⟨t,ht,he⟩
    refine ⟨RingHom.ext fun a => (he ⟨a.val,(hE.trans hF) a.2⟩).1 a.2,?_⟩
    have hv : σ ∘ A.extend hF = y t := funext fun i => (he _).2.2 i rfl
    rw [hv]
    exact (hy t ht).2
  have hl : mass (packet E F z x S y) ≤ A.mass hF T := by
    unfold DiskMoments.Point.mass mass
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Set.ncard_le_ncard hu (Set.toFinite _))) (Nat.cast_nonneg _)
  exact ⟨hp.trans_le hl,hb.trans (mul_le_mul_of_nonneg_left hl (by positivity))⟩

end
end ZilberPink.Precision.LineApprox.LocalPacket.Cluster.Curve
