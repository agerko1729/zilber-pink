import ZilberPink.PeriodOrderRanks
import ZilberPink.FFSubsystemSum
import ZilberPink.MKAdjoint
import ZilberPink.PeriodFactorAdjoint

/-!
# Hodge representations cannot increase period dimension
-/

namespace ZilberPink.Coordinates.Variation

open Function Set Filter
open scoped Topology
noncomputable section

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T]
  {n m r : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel T m}
  {Γ : Subgroup (RationalChange r)}

variable [IrreducibleSpace X] {V : Variation M r} {x z : X}

variable {s : ℕ} {W : Variation M s}

theorem LocalHodgeRepresentation.contractsWith (h : V.LocalHodgeRepresentation W) :
    W.ContractsWith V := by
  intro Y hp
  apply W.period_zero_of_flag_germs Y
  intro k d f hf hY hk
  obtain ⟨i,j,φ,hn⟩ := h (f 0)
  have hi := hn.self.1
  have hj := hn.self.2.1
  filter_upwards [hf.eventually_of_near hn,V.eventually_step_eq_of_period_zero hp hf hY hi,
    hf.eventually_of_near (W.openPatch k _ hk),hf.eventually_of_near (W.locallyConstant k j _ hk hj)]
    with t ht he hk' he' p
  have hu := V.polarized i (f t) ht.1
  have hv := V.polarized i (f 0) hi
  have hq := (W.polarized j (f t) ht.2.1).basis
  have hz := (W.polarized j (f 0) hj).basis
  have ha (u : ℂ) (hu' : u ≠ 0) :
      (1 : Mat s) * torusOperator W.weight W.label (W.H j (f t)) u =
        torusOperator W.weight W.label (W.H j (f 0)) u * 1 := by
    rw [one_mul,mul_one,← ht.2.2.2 u hu',← hn.self.2.2.2 u hu']
    exact congrArg φ (torusOperator_eq_of_pieces_eq _ _ _ _ _ hu.basis hv.basis (hu.piece_eq_of_step_eq hv he) u)
  have hb := (WeightZeroMap.of_common_weight hq hz ha).step_image (by simp) hq hz p
  rw [show (1 : Mat s).mulVec = id from funext Matrix.one_mulVec,image_id] at hb
  have hr : (W.transition hk' ht.2.1).l = (W.transition hk hj).l :=
    congrArg (fun t => t.map (Int.castRingHom ℂ)) he'
  rw [← W.transition_step hk' ht.2.1 p,hr,hb,W.transition_step hk hj p]

theorem LocalHodgeRepresentation.period_le (h : V.LocalHodgeRepresentation W) (hs : M.Smooth) (Y : Subvariety X) :
    W.data.p Y ≤ V.data.p Y :=
  h.contractsWith.period_le hs Y
end
end ZilberPink.Coordinates.Variation
