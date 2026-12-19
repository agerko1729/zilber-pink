import ZilberPink.CuspEquationsBounds
import ZilberPink.UniformClassCompact

/-! # Bounded grading error gives bounded logarithmic offsets -/

namespace ZilberPink.Coordinates.JointCusp

open Matrix WeightDescent Set
open scoped Matrix.Norms.Elementwise
variable {r k : ℕ} {w p : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {B : Mat r} (N : Fin k → Mat r)

theorem bounded_offset (A : Vec k →ₗ[ℂ] Vec r) (C : ℝ) :
    ∃ L : ℝ, ∀ z, ‖A z‖ ≤ C → ∃ c, ‖c‖ ≤ L ∧ A (z-c) = 0 := by
  obtain ⟨g,hg⟩ := A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict
  refine ⟨‖g.toContinuousLinearMap‖ * C,fun z hz => ⟨g (A.rangeRestrict z),?_,?_⟩⟩
  · exact (g.toContinuousLinearMap.le_opNorm _).trans (mul_le_mul_of_nonneg_left hz (norm_nonneg _))
  rw [map_sub,sub_eq_zero]
  exact congrArg Subtype.val (LinearMap.congr_fun hg (A.rangeRestrict z)).symm

theorem grading_offsets (hw : w = 2*p) (C K : ℝ) :
    ∃ (L : ℝ) (S : Finset (Vec r)), ∀ (z : Vec k) (B : Mat r),
      Polarized w a Q B → ‖grade w a B - generator N z‖ ≤ C →
      ∀ v, Integral v → v ∈ step a B p → ‖v‖ ≤ K →
        v ∈ S ∧ ∃ c : Vec k, ‖c‖ ≤ L ∧ direction N v (z-c) = 0 := by
  classical
  obtain ⟨M,hM⟩ := UniformClass.apply_bound (r := r) C K
  let S := (MetricCompact.finite_integral_norm_le (I := Fin r) K).toFinset
  choose f hf using fun i : S => bounded_offset (direction N i.val) M
  obtain ⟨L,hL⟩ := (finite_range f).bddAbove
  refine ⟨L,S,fun z B hB hz v hv hp hK => ?_⟩
  have he := (hB.piece_iff_steps p v).mpr ⟨hp,by rw [hv.real,show w-p = p by omega]; exact hp⟩
  have hh : ‖direction N v z‖ ≤ M := by
    have ht := hM _ hz v hK
    rw [sub_mulVec,grade_piece w hB.basis he,show 2*p-w = 0 by omega,Int.cast_zero,zero_smul,zero_sub,norm_neg] at ht
    exact ht
  have hv' : v ∈ S := (MetricCompact.finite_integral_norm_le (I := Fin r) K).mem_toFinset.mpr ⟨hv,hK⟩
  obtain ⟨c,hc,he⟩ := hf ⟨v,hv'⟩ z hh
  exact ⟨hv',c,hc.trans (hL (mem_range_self _)),he⟩

end ZilberPink.Coordinates.JointCusp
