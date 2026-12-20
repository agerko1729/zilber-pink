import ZilberPink.FrozenPowerTest

/-! Transferring tests under local Hodge representations with the period bound on the represented variation. -/

namespace ZilberPink.Coordinates.ShortPower

open Set Function ModelObj WeightedVariation
noncomputable section

variable {A B : ModelObj} {w : ℤ} {d : ℕ}


variable {r s : ℕ} {U : Variation A.M r} {T : Variation A.M s}
    {V : WeightedVariation A.M w} {W : WeightedVariation B.M w}

theorem Inputs.representation (h : Inputs d U) (hr : U.LocalHodgeRepresentation T) : Inputs d T :=
  fun Y hY => (h Y hY).subset (hr.optima_subset A.smooth _)

theorem Inputs.finite_of_period (h : Inputs d U) (hp : U.data.p (whole A.X) ≤ d) : U.FiniteOptima := by
  apply U.finiteOptima_iff_nondense_slices.mpr
  intro D f hf _ _ he
  have hd : sdim (whole D.X) ≤ d := by
    rw [←he,U.pullback_period hf A.smooth]
    exact (U.period_mono (le_whole _)).trans hp
  exact (U.pullback hf).numerical_nondense_of_finiteOptima (h.pullback hf hd)

theorem Inputs.regular (h : Inputs d U) {f : B.X → A.X} (hf : B.M.RegularInCharts A.M f) :
    Inputs d (U.pullback hf) :=
  inputs_iff.mpr fun C _ hg hc => h.pullback (A:=C) (hf.comp hg) hc

theorem Inputs.finite_input (h : Inputs d U) {S : Set A.X} (hc : IsClosed S)
    (hp : ∀ Y ∈ inside S, U.data.p Y ≤ d) : (optima U.data.e (inside S)).Finite := by
  letI := A.M.noetherian
  apply finite_optima_of_local_drops hc
  intro Y hY
  obtain ⟨D⟩ := A.exists_smoothPiece Y
  have he : (U.pullback D.regular).data.p (whole D.B.X) ≤ d := by
    rw [U.pullback_period D.regular A.smooth,D.image_of_whole]
    exact hp Y hY
  exact D.source_drops_of_nondense U
    ((U.pullback D.regular).numerical_nondense_of_finiteOptima ((h.regular D.regular).finite_of_period he))

theorem Test.inputs_fixed (h : Test d W) (hm : Matches V W) (C : WeightedVariation A.M w)
    (hc : C.V.data.p (whole A.X) = 0) : Inputs d (V.plus C).V := by
  apply inputs_iff.mpr
  intro D f hf hd
  let R := pullback hf V
  let S := pullback hf C
  have he : S.V.data.p (whole D.X) = 0 := by
    change (C.V.pullback hf).data.p _ = 0
    rw [C.V.pullback_period hf A.smooth]
    exact le_antisymm ((C.V.period_mono (le_whole _)).trans_eq hc) (Int.natCast_nonneg _)
  exact h.finite_fixed ((R.V.period_le_sdim _).trans hd) (hm.pullback hf) S he

theorem Test.finite_represented_fixed (h : Test d W) (hm : Matches V W) (C : WeightedVariation A.M w)
    (hc : C.V.data.p (whole A.X) = 0) (hr : (V.plus C).V.LocalHodgeRepresentation T) (hp : T.data.p (whole A.X) ≤ d) :
    T.FiniteOptima :=
  ((h.inputs_fixed hm C hc).representation hr).finite_of_period hp

theorem Test.inputs_moving {z : A.X} {R : WeightedVariation B.M 0} (h : Test d R)
    (D : U.MonodromySplit A.smooth z) (hm : Matches D.moving.weighted R) : Inputs d U := by
  have hi := h.inputs_fixed hm D.fixed.weighted D.zero
  have he : D.joint.V.data.e = U.data.e := by
    funext Y
    rw [Variation.source_defect_sdim,Variation.source_defect_sdim,D.orbit]
  exact fun Y hY => he ▸ hi Y hY

end
end ZilberPink.Coordinates.ShortPower
