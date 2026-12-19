import ZilberPink.WeilBandBalance

/-! # The two triangular conditions on a splitting -/

namespace ZilberPink.Coordinates.WeilBand

open Matrix SplitLimit Module

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {B C L T : Mat r} {Q : Matrix (Fin r) (Fin r) ℚ}

private theorem star_of_high (hB : Polarized w a Q B) {p : ℤ} {v : Vec r}
    (hv : ∀ i, p < a i → B⁻¹.mulVec v i = 0) : star v ∈ step a B (w-p) := by
  let u := B⁻¹.mulVec v
  have he : v = ∑ i, u i • B.col i := by
    have hh : B.mulVec u = v := by rw [show u = _ from rfl,mulVec_mulVec,B.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hB.basis),one_mulVec]
    rw [← hh]
    funext i
    simp [mulVec,dotProduct,Finset.sum_apply,mul_comm]
  rw [he,star_sum]
  apply Submodule.sum_mem (stepSpace a B _)
  intro i _
  by_cases ht : p < a i
  · rw [show u i = 0 from hv _ ht,zero_smul,star_zero]
    exact Submodule.zero_mem _
  rw [star_smul]
  exact Submodule.smul_mem _ _ (piece_le_step (by omega) (hB.realForm _ _ (column_in_piece a B i)))

theorem Triangles.maps (h : Triangles a B L T) (hB : Polarized w a Q B) (p : ℤ) :
    Set.MapsTo (L*T).mulVec (step a B p) (step a B p) ∧
    ∀ v ∈ piece a B p, L.mulVec (star (T.mulVec v)) ∈ step a B (w-p) := by
  have hu := isUnit_iff_ne_zero.mpr hB.basis
  constructor
  · rintro _ ⟨v,hv,rfl⟩
    refine (mem_step_iff a B hu _ _).mpr fun i hi => ?_
    rw [mulVec_mulVec,mulVec_mulVec]
    change ∑ j, entries B (L*T) i j * v j = 0
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases ht : p ≤ a j
    · rw [h.upper i j ((lt_of_not_ge hi).trans_le ht),zero_mul]
    rw [hv j ht,mul_zero]
  rintro _ ⟨v,hv,rfl⟩
  rw [← bar_bar L,bar_action]
  refine star_of_high hB fun i hi => ?_
  rw [mulVec_mulVec _ (bar L),mulVec_mulVec,mulVec_mulVec]
  change ∑ j, entries B (bar L*T) i j * v j = 0
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases he : a j = p
  · rw [h.lower i j (he.trans_lt hi),zero_mul]
  rw [hv j he,mul_zero]

end ZilberPink.Coordinates.WeilBand
