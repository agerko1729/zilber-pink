import ZilberPink.MotionRadius

/-!
# Relative derivatives of the partition of unity
-/

namespace ZilberPink.Energy.Motion

open Function Set Filter
open scoped Topology
noncomputable section

variable {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] (p : ι ↪ ℂ)

variable {x : ℂ} (hx : x ∉ range p)
include hx

theorem sq_rel (i : ι) : Rel x (2 / radius p x) (sq p i) := by
  have hd := ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const (p i)).norm_sq
  refine ⟨(sq_pos p i hx).le,hd.differentiableAt,fun v hv => ?_⟩
  change |fderiv ℝ (fun z => ‖id z-p i‖^2) x v| ≤ _
  rw [hd.fderiv]
  change |2 • inner ℝ (x-p i) v| ≤ _
  have he : |inner ℝ (x-p i) v| ≤ ‖x-p i‖ :=
    (abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hv)
  rw [two_smul,← two_mul,abs_mul,abs_two,div_mul_eq_mul_div,le_div_iff₀ (radius_pos p hx)]
  unfold sq
  nlinarith only [mul_le_mul he (radius_le p i x) (radius_pos p hx).le (norm_nonneg _)]

theorem radius_rel : Rel x (2 / radius p x) (radiusSq p) := by
  have h := Rel.sum Finset.univ (fun i _ => (sq_rel p hx i).inv (sq_pos p i hx).ne')
  have hr : 0 < ∑ i, (sq p i x)⁻¹ := Finset.sum_pos (fun i _ => inv_pos.mpr (sq_pos p i hx))
    Finset.univ_nonempty
  refine (h.inv hr.ne').congr ?_
  exact ((finite_range p).isClosed.isOpen_compl.eventually_mem hx).mono fun y hy => radius_repr p hy

theorem weight_rel (i : ι) : Rel x (4 / radius p x) (weight p i) := by
  have h := (radius_rel p hx).mul ((sq_rel p hx i).inv (sq_pos p i hx).ne')
  rw [← add_div,show (2:ℝ)+2 = 4 by norm_num] at h
  refine h.congr ?_
  exact ((finite_range p).isClosed.isOpen_compl.eventually_mem hx).mono fun y hy => weight_repr p i hy

end
end ZilberPink.Energy.Motion
