import ZilberPink.ACWMetric
import ZilberPink.PolarizationSum

/-!
# The two neighboring Hodge levels

In a polarized splitting a real horizontal operator
has bandwidth one. For a homogeneous degeneration,
the two off-diagonal parts of the grading operator
are opposite imaginary multiples of these entries.
-/

namespace ZilberPink.Coordinates.SplitLimit

open Matrix WeightEstimate Set
open scoped ComplexOrder

noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ} {B N Y : Mat r}

def entries (B T : Mat r) : Mat r := B⁻¹ * T * B

theorem entries_apply (i j : Fin r) (T : Mat r) :
    entries B T i j = B⁻¹.mulVec (T.mulVec (fun k => B k j)) i := by
  unfold entries
  rw [mul_assoc]
  rfl

theorem kills_high (hB : Polarized w a Q B) {v : Vec r} {p : ℤ}
    (hv : star v ∈ step a B (w-p)) (i : Fin r) (hi : p < a i) : B⁻¹.mulVec v i = 0 := by
  have hp := SplitAnalytic.projector_kills a B hB (p+1)
    (show star v ∈ step a B (w+1-(p+1)) by rwa [add_sub_add_right_eq_sub])
  rw [star_star,SplitAnalytic.projector,SplitAnalytic.op,← mulVec_mulVec,← mulVec_mulVec] at hp
  have he := congrArg (B⁻¹).mulVec hp
  rw [mulVec_mulVec,B.nonsing_inv_mul (isUnit_iff_ne_zero.mpr hB.basis),one_mulVec,mulVec_zero] at he
  have hh : p+1 ≤ a i := by omega
  simpa only [mulVec_diagonal,SplitAnalytic.above,if_pos hh,one_mul,Pi.zero_apply] using congrFun he i

structure Relations (w : ℤ) (a : Fin r → ℤ) (Q : Matrix (Fin r) (Fin r) ℚ) (B N Y : Mat r) : Prop where
  pol : Polarized w a Q B
  n : skew Q N
  y : skew Q Y
  bracket : Y*N - N*Y = (-2:ℂ) • N
  lower : ∀ p, MapsTo N.mulVec (step a B p) (step a B (p-1))
  preserve : ∀ p, MapsTo (Y + (2*Complex.I) • N).mulVec (step a B p) (step a B p)

namespace Relations
variable (h : Relations w a Q B N Y) {i j : Fin r}
include h

theorem below (hi : a i < a j) :
    entries B Y i j = -2*Complex.I*entries B N i j ∧ (a i+1 < a j → entries B N i j = 0) := by
  have hc := piece_le_step le_rfl (column_in_piece a B j)
  have hu := isUnit_iff_ne_zero.mpr h.pol.basis
  have hy := (mem_step_iff a B hu _ _).mp (h.preserve _ hc) i hi.not_ge
  rw [add_mulVec,smul_mulVec,mulVec_add,mulVec_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at hy
  simp only [entries_apply]
  refine ⟨?_,fun he => (mem_step_iff a B hu _ _).mp (h.lower _ hc) i (by omega)⟩
  linear_combination hy

theorem above (hi : a j < a i) :
    entries B Y i j = 2*Complex.I*entries B N i j ∧ (a j+1 < a i → entries B N i j = 0) := by
  let v := fun k => B k j
  have hc : star v ∈ step a B (w-a j) := piece_le_step le_rfl (h.pol.realForm _ _ (column_in_piece a B j))
  have hv : star ((Y - (2*Complex.I) • N).mulVec v) = (Y + (2*Complex.I) • N).mulVec (star v) := by
    simp [sub_mulVec,add_mulVec,smul_mulVec,star_action h.n.1,star_action h.y.1,star_smul]
  have hy := kills_high h.pol (hv.symm ▸ h.preserve _ hc) i hi
  rw [sub_mulVec,smul_mulVec,mulVec_sub,mulVec_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sub_eq_zero] at hy
  simp only [entries_apply]
  refine ⟨hy,fun hi => kills_high h.pol (p := a j+1) ?_ i hi⟩
  rw [star_action h.n.1,sub_add_eq_sub_sub]
  exact h.lower _ hc

end Relations

end
end ZilberPink.Coordinates.SplitLimit
