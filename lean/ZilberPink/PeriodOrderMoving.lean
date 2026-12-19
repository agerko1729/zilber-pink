import ZilberPink.PeriodOrderRepresentation

/-!
# The moving adjoint preserves period dimension on every irreducible subvariety
-/

namespace ZilberPink.Coordinates.Variation

open Function Set Filter
open scoped Topology
noncomputable section

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T]
  {n m r : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel T m}
  {Γ : Subgroup (RationalChange r)}

variable [IrreducibleSpace X] {V : Variation M r} {x z : X}

variable {hs : M.Smooth} (D : V.MonodromySplit hs z)

theorem MonodromySplit.contractsWith : V.ContractsWith D.moving.variation := by
  intro Y hy
  have hf : D.fixed.variation.data.p Y = 0 :=
    le_antisymm ((D.fixed.variation.period_mono (le_whole Y)).trans_eq D.zero) (Int.natCast_nonneg _)
  obtain ⟨A,T,he,ht⟩ := D.moving.exists_join_period_zero D.fixed D.disjoint hy hf
  have hc : (V.based hs z).CapturesBrackets A.space := he.symm ▸ D.captures
  have ha := (V.based hs z).orbit_subsystem T hc Y
  rw [V.based_data hs z] at ha
  have hl := (V.endSubsystem_representation hs z T).period_add_orbit_le_of_zero hs ht
  have hn : 0 ≤ V.data.p Y := Int.natCast_nonneg _
  omega

/-- Equality concerns period dimensions. The moving summand
alone need not preserve the orbit dimension or numerical defect. -/
theorem MonodromySplit.moving_period : D.moving.variation.data.p = V.data.p :=
  funext fun Y => le_antisymm ((V.endSubsystem_representation hs z D.moving).period_le hs Y)
    (D.contractsWith.period_le hs Y)
end
end ZilberPink.Coordinates.Variation
