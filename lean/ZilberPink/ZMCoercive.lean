import ZilberPink.NGComplex
import ZilberPink.NGPotential

/-!
# Coercivity for the potential at a fixed fiber

The positive quadratic form on real vectors controls
each entry in a marking. The constant can depend on
the fiber and on the choice of a path to it.
-/

namespace ZilberPink.Coordinates.FixedPart.Pencil

open Set Metric SplitAnalytic FiniteMonodromy

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} (D : Pencil w a)
    {Q : Matrix (Fin r) (Fin r) ℚ} {B : Mat r}

theorem continuous_total : Continuous (D.total Q B) := by
  exact continuous_finsetSum _ fun p _ => continuous_const.mul
    (continuous_energy.comp (projector a B p).mulVecLin.continuous_of_finiteDimensional)

theorem total_smul (c : ℂ) (u : Vec r) : D.total Q B (c • u) = ‖c‖^2 * D.total Q B u := by
  unfold total
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Matrix.mulVec_smul,energy_smul,mul_left_comm]

theorem real_norm_bound (hD : D.Good) (hB : Polarized w a Q B) (A : RationalChange r) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : Vec r, star u = u → u ≠ 0 →
      ‖u‖ ≤ 1 + C * D.total Q B (A.l.mulVec u) := by
  let g := fun u : Vec r => D.total Q B (A.l.mulVec u)
  have hc : Continuous g := D.continuous_total.comp A.l.mulVecLin.continuous_of_finiteDimensional
  have hp (u : Vec r) (hr : star u = u) (hn : u ≠ 0) : 0 < g u :=
    (hD Q B hB (A.l.mulVec u) (by rw [A.star_mulVec_l,hr]) ((A⁻¹).mulVec_v_ne_zero hn)).1
  let S := sphere (0 : Vec r) 1 ∩ {u | star u = u}
  have hs : IsCompact S := (isCompact_sphere _ _).inter_right (isClosed_eq continuous_star continuous_id)
  let f := fun u : Vec r => ‖u‖^2 / g u
  have hf : ContinuousOn f S := (continuous_norm.pow 2).continuousOn.div hc.continuousOn fun u hu =>
    (hp u hu.2 (by intro he; have hh := hu.1; simp [he] at hh)).ne'
  obtain ⟨C,hC⟩ := (hs.image_of_continuousOn hf).bddAbove
  refine ⟨max C 1,lt_of_lt_of_le zero_lt_one (le_max_right ..),fun u hr hn => ?_⟩
  let c := (‖u‖ : ℂ)⁻¹
  have hn' : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hn
  have hcn : ‖c‖ = ‖u‖⁻¹ := by simp [c]
  have hu : c • u ∈ S := by
    refine ⟨?_,?_⟩
    · simp only [mem_sphere,dist_zero_right,norm_smul,hcn,inv_mul_cancel₀ hn']
    change star (c • u) = c • u
    simp [c,star_smul,hr]
  have he : f (c • u) = f u := by
    simp only [f,g,norm_smul,mul_pow,Matrix.mulVec_smul,total_smul]
    exact mul_div_mul_left _ _ (pow_ne_zero _ (hcn.trans_ne (inv_ne_zero hn')))
  have hm := (hC (mem_image_of_mem _ hu)).trans (le_max_left C 1)
  rw [he] at hm
  have ht := (div_le_iff₀ (hp u hr hn)).mp hm
  change ‖u‖ ≤ 1 + max C 1 * g u
  nlinarith only [ht,sq_nonneg (‖u‖-1/2)]

end ZilberPink.Coordinates.FixedPart.Pencil
