import ZilberPink.SpinDimensionDefs

/-! A ternary factor contributes one dimension precisely when it moves independently of each other factor. -/

namespace ZilberPink.Fuchsian.SpinSquare.Dimension

open Coordinates Matrix Module Function Set WeightedVariation HodgeSum
noncomputable section

variable {A D : Frame}

theorem Frame.Matches.symm (h : A.Matches D) : D.Matches A := by
  obtain ⟨e,he,hp⟩ := h
  refine ⟨e.reverse,he.reverse,?_⟩
  change e.v.mulVec '' piece D.label D.H 1 = piece A.label A.H 1
  rw [←hp,Set.image_image]
  simp only [Matrix.mulVec_mulVec,e.vl,Matrix.one_mulVec,Set.image_id']

abbrev delta (U T : WeightedVariation base.M 0) : ℤ :=
  (U.plus T).V.pointOrbitRank Joint.mark - T.V.pointOrbitRank Joint.mark

private theorem restriction_le (U T : WeightedVariation base.M 0) :
    PairGain.restriction U T Joint.mark ≤ U.V.pointLieSpace Joint.mark :=
  fun X h => PairGain.project_first U T Joint.mark ((PairGain.mem_left U T Joint.mark X).mp h.2)

theorem delta_bounds (U T : WeightedVariation base.M 0) :
    0 ≤ delta U T ∧ delta U T ≤ U.V.pointOrbitRank Joint.mark := by
  unfold delta
  rw [PairGain.rank_restriction]
  exact ⟨Filtered.rank_nonneg _ _,Filtered.rank_mono _ (restriction_le U T)⟩

theorem Frame.Matches.rank_eq (h : A.Matches D) : A.rank = D.rank := by
  have aux (A D : Frame) (h : A.Matches D) : D.rank ≤ A.rank := by
    have h₀ := (delta_bounds A.system D.system).1
    change 0 ≤ Joint.rank (A.polarized.block D.polarized) - D.rank at h₀
    rw [Joint.rank_of_match A.polarized D.polarized A.shape D.shape h] at h₀
    exact sub_nonneg.mp h₀
  exact le_antisymm (aux D A h.symm) (aux A D h)

theorem pair_one (A D : Frame) :
    delta A.system D.system = 1 ↔ A.rank = 1 ∧ ¬A.Matches D := by
  have h := delta_bounds A.system D.system
  change 0 ≤ delta A.system D.system ∧ delta A.system D.system ≤ A.rank at h
  have hA := A.bounds
  have hD := D.bounds
  constructor
  · intro he
    refine ⟨by omega,fun hm => ?_⟩
    change Joint.rank (A.polarized.block D.polarized) - D.rank = 1 at he
    rw [Joint.rank_of_match A.polarized D.polarized A.shape D.shape hm] at he
    change A.rank - D.rank = 1 at he
    rw [hm.rank_eq,sub_self] at he
    omega
  rintro ⟨ha,hm⟩
  change Joint.rank (A.polarized.block D.polarized) - D.rank = 1
  by_cases hd : D.rank = 1
  · rw [(Joint.rank_two_iff A.polarized D.polarized A.shape D.shape ha hd).mpr hm,hd]
    omega
  have hb := Joint.bounds A.polarized D.polarized
  change A.rank ≤ Joint.rank (A.polarized.block D.polarized) ∧
    Joint.rank (A.polarized.block D.polarized) ≤ A.rank + D.rank at hb
  omega

theorem delta_one_plus (A : Frame) (V T : WeightedVariation base.M 0) :
    delta A.system (V.plus T) = 1 ↔ delta A.system V = 1 ∧ delta A.system T = 1 := by
  let U := A.system
  let H := parabolicSpace U.V.label (U.V.H Joint.mark Joint.mark)
  let R := fun T => PairGain.restriction U T Joint.mark
  have eqn (T : WeightedVariation base.M 0) : delta U T = Filtered.rank H (R T) :=
    PairGain.rank_restriction U T Joint.mark
  have hh : delta U (V.plus T) + Filtered.rank H (R V ⊔ R T) = delta U V + delta U T :=
    PairLoss.point_identity U V T Joint.mark
  have hs : Filtered.rank H (R V ⊔ R T) ≤ 1 :=
    (Filtered.rank_mono H (sup_le (restriction_le U V) (restriction_le U T))).trans A.bounds.2
  have he : R (V.plus T) = R V ⊓ R T := PairGain.restriction_plus U V T Joint.mark
  have hv : delta U (V.plus T) ≤ delta U V := by
    rw [eqn,eqn,he]
    exact Filtered.rank_mono H inf_le_left
  have ht : delta U (V.plus T) ≤ delta U T := by
    rw [eqn,eqn,he]
    exact Filtered.rank_mono H inf_le_right
  have h₁ := (delta_bounds U V).2.trans A.bounds.2
  have h₂ := (delta_bounds U T).2.trans A.bounds.2
  change delta U (V.plus T) = 1 ↔ delta U V = 1 ∧ delta U T = 1
  omega

end
end ZilberPink.Fuchsian.SpinSquare.Dimension
