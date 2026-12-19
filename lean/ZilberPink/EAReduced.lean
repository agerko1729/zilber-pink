import ZilberPink.EAMaximal
import ZilberPink.FFSubsystemSum
import ZilberPink.FFComposition

/-!
# The remainder has no constant subsystem

Subspaces in a joint sum may meet the lattice in more than
the sum of the given lattices. We use a saturated sum to
test maximality.
-/

namespace ZilberPink.Coordinates.Variation

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r s t : ℕ}
    {M : ProjectiveModel X n} {V : Variation M r} {E : IntegralEmbedding r s}
    {F : IntegralEmbedding r t} {U : Submodule ℂ (Vec r)}

theorem fixed_disjoint_zero (h : E.space ∈ maximalMembers (V.fixedSpaces U))
    (H : V.Subsystem F) (hle : F.space ≤ U) (hd : Disjoint E.space F.space)
    (hp : H.variation.data.p (whole X) = 0) : t = 0 := by
  obtain ⟨a, A, D, he, hz⟩ := h.1.2
  obtain ⟨K, B, hk, hb⟩ := D.exists_join_period_zero H (by rwa [he]) hz hp
  rw [he] at hk
  have hj : E.space ⊔ F.space ∈ V.fixedSpaces U :=
    ⟨sup_le h.1.1 hle, _, K, B, hk, hb⟩
  have he' : E.space = E.space ⊔ F.space :=
    le_sup_left.eq_or_lt.resolve_right (h.2 _ hj)
  have hl : F.space ≤ E.space := he'.symm ▸ le_sup_right
  apply F.space_eq_bot_iff.mp
  exact bot_unique (le_inf hl le_rfl |>.trans hd.le_bot)

theorem reduced_of_disjoint (h : E.space ∈ maximalMembers (V.fixedSpaces U))
    (H : V.Subsystem F) (hle : F.space ≤ U) (hd : Disjoint E.space F.space) :
    H.variation.NoFixedSubsystem := by
  intro _ A D hp
  have ha := F.space_comp_le A
  exact fixed_disjoint_zero h (H.comp D) (ha.trans hle) (hd.mono_right ha)
    ((H.comp_period D _).trans hp)

end ZilberPink.Coordinates.Variation
