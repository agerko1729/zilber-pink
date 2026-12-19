import ZilberPink.MovingTestFamily

/-!
# A uniform Weil diagonal estimate on a family of upper half-planes

This uses the forward inequality in the transverse comparison
of `MovingTestTransverse`.
-/

namespace ZilberPink.Coordinates.WeightEstimate.Pencils

open Filter Set Metric PuncturedLine HodgeMinors DiskMetric FixedPart
open scoped Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {r : ℕ}
    {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ} {H : E → ℂ → Mat r} {N : Mat r}

private theorem outward_bound {U : Set E} (hU : U ∈ 𝓝 (0:E))
    (hh : ∀ z : ℂ, 0 < z.im → ∀ (y : E) (c : ℂ), c • y ∈ U → HorizontalAt w a Q (fun t => H (t • y) z) c) :
    ∀ᶠ y in 𝓝 (0:E), ∀ z : ℂ, 0 < z.im → ∀ v : Vec r, star v = v →
      sq w a Q (H y z) v ≤ (5/4) * sq w a Q (H 0 z) v := by
  obtain ⟨R,hR,hU⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨L,hL,hb⟩ := exists_disk_bound w a
  have hl : 0 < L := by linarith only [hL]
  filter_upwards [ball_mem_nhds (0:E) (div_pos hR hl)] with y hy z hz v hv
  have hy' : ‖y‖ < R/L := by simpa using hy
  let K := fun t : ℂ => H (t • y) z
  have hk (c : ℂ) (hc : ‖c‖ ≤ L*1) : ∀ᶠ t in 𝓝 c, HorizontalAt w a Q K t := by
    have hn : ‖c • y‖ < R := by
      rw [norm_smul]
      exact (mul_le_mul_of_nonneg_right (by simpa only [mul_one] using hc) (norm_nonneg _)).trans_lt
        (by simpa only [mul_comm] using (lt_div_iff₀ hl).mp hy')
    have ha : Continuous (fun t : ℂ => ‖t • y‖) := by fun_prop
    filter_upwards [(ha.tendsto c).eventually (gt_mem_nhds hn)] with t ht
    exact hh _ hz y t (hU (by simpa using ht))
  simpa only [K,one_smul,zero_smul] using hb Q K 1 zero_lt_one hk 1 (by simp) v hv

theorem diagonal (h : Pencils w a Q H N) :
    ∃ (C : ℝ) (n : ℕ), 0 ≤ C ∧ ∀ᶠ y in 𝓝 (0:E), ∀ z : ℂ, 1 ≤ z.im →
      ∀ i, (weilForm w a Q (H y z) i i).re ≤ C * ‖z‖^n := by
  obtain ⟨C,n,hC⟩ := halfplane_diagonal h.shift.self_of_nhds.horizontal
  obtain ⟨U,hU,hT⟩ := h.transverse
  refine ⟨(5/4) * C * 2^n,n,by positivity,?_⟩
  filter_upwards [outward_bound hU hT] with y hy z hz i
  have hs := hy z (zero_lt_one.trans_le hz) (Pi.single i 1) (by simp)
  simp only [DiskMetric.sq,MetricCompact.quadratic,Pi.star_single,star_one,
    Matrix.mulVec_single_one,single_one_dotProduct,Matrix.col_apply] at hs
  refine hs.trans ((mul_le_mul_of_nonneg_left (hC z hz i) (by norm_num)).trans ?_)
  rw [mul_assoc,mul_assoc,← mul_pow]
  gcongr
  linarith only [hz,Complex.im_le_norm z]

end ZilberPink.Coordinates.WeightEstimate.Pencils
